"""Exploratory sampling for the shared-interval small-angle calibration.

Run with py -3 rightpilot/arc25_small_diagnostic.py. Results are floating
point diagnostics only and do not certify the continuous parameter ranges.
"""
import argparse
import math


def coefficients(z):
    a, b = math.sqrt(1-z), math.sqrt(z)
    d, k = 1-a, 2*a-1

    def lengths(y):
        return math.hypot(b*y, d), math.hypot(y-a*k, b*k)

    lo, hi = 0., a*k
    for _ in range(80):
        y = (lo+hi)/2
        A, B = lengths(y)
        if 2*z*y/A+(y-a*k)/B < 0:
            lo = y
        else:
            hi = y
    y = (lo+hi)/2
    A, B = lengths(y)
    nu = ((k-a*y)/B-d/A)/b
    eta = (a*d-z*y)/(b*A)
    lam2 = eta-a*nu
    lam1 = ((a*b*y+b*d)/A-z*nu)/a
    return a, b, y, lam1, lam2, nu, eta


def force(z, sigma, m, coeff):
    a, b, _, l1, l2, nu, eta = coeff
    w = [l1+l2+11/20*sigma, nu+29/20*sigma, nu-3/2*sigma,
         eta-11/50*sigma, eta+a*29/20*sigma]
    c, s = math.cos(sigma), math.sin(sigma)
    bit = lambda i: bool(m & (1 << i))

    def triple(i, j, k, u, v, t):
        return (int(bit(i))-int(bit(k)))*u + (int(bit(j))-int(bit(k)))*v

    def pair(i, j, u):
        return (int(bit(i))-int(bit(j)))*u

    cols = [
        triple(0, 9, 4, 1, complex(-(1-z), -a*b), complex(-z, a*b)),
        triple(13, 3, 8, complex(a*c+b*s, a*s-b*c),
               complex(-b*s, b*c), complex(-a*c, -a*s)),
        triple(0, 10, 5, complex(a, 0), complex(0, -b), complex(-a, b)),
        pair(14, 0, 1), pair(7, 8, complex(-c, -s)),
    ]
    return sum(x*y for x, y in zip(w, cols))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--z-steps", type=int, default=100)
    parser.add_argument("--sigma-steps", type=int, default=40)
    args = parser.parse_args()
    masks = [1,2,3,4,6,7,8,12,14,15,16,24,28,30,31,63,127,255,256,512,
             768,1024,1536,1792,2048,3072,3584,3840,4096,6144,7168,7680,
             7936,8192,12288,14336,15360,15872,16128]
    critical = [31,255,1536,1792,3584,3840,7680,7936]
    ranges = [[] for _ in range(7)]
    max_norm = {m: (-1., None) for m in masks}
    max_deriv = {m: (-math.inf, None) for m in critical}
    for iz in range(args.z_steps+1):
        z = .237+.001*iz/args.z_steps
        coeff = coefficients(z)
        for r, v in zip(ranges, coeff):
            r.append(v)
        for it in range(args.sigma_steps+1):
            sigma = .01*it/args.sigma_steps
            for m in masks:
                f = force(z, sigma, m, coeff)
                if abs(f) > max_norm[m][0]:
                    max_norm[m] = abs(f), (z, sigma)
                if m in max_deriv:
                    eps = 1e-7
                    q = (abs(force(z, sigma+eps, m, coeff))**2 -
                         abs(force(z, sigma-eps, m, coeff))**2)/(2*eps)
                    if q > max_deriv[m][0]:
                        max_deriv[m] = q, (z, sigma)
    print("Coefficient min/max (a,b,y,lam1,lam2,nu,eta)")
    for r in ranges:
        print(f"{min(r):.12g} {max(r):.12g}")
    print("Maximum norm by mask")
    for m, (v, at) in max_norm.items():
        print(f"{m:5d} {v:.12g} {at}")
    print("Maximum sampled derivative of squared norm for critical masks")
    for m, (v, at) in max_deriv.items():
        print(f"{m:5d} {v:.12g} {at}")


if __name__ == "__main__":
    main()
