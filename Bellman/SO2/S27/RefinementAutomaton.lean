import Bellman.SO2.S27.OrderCover
import Mathlib.Data.Nat.Bits

/-! The compact automaton and allowed masks are extracted from the original
S27 rational certificate. The finite checker audits the accepted runs. -/
namespace Bellman.SO2.S27.OrderCover

def originalRefinementCycle : String := "TadpoWfvqJjkMgertUbysHihF"

def maskOf (first length : Nat) : Nat :=
  let mask := ((List.range length).map (fun i => 2^((first+i)%25))).sum
  min mask (33554431-mask)

def allTransitions : Array (Array (Option Nat)) := #[
  #[none,some 0,none,none,some 0,none,some 0,none,none,none,some 0,none,none,some 0,none,none,some 0,none,some 0,none,none,none,some 0,none,none],
  #[none,some 1,none,none,some 1,none,some 1,some 0,none,none,some 1,none,none,some 1,none,none,some 1,none,some 1,none,none,none,some 1,none,none],
  #[none,some 2,none,none,some 2,none,some 2,none,some 0,none,some 2,none,none,some 2,none,none,some 2,none,some 2,none,none,none,some 2,none,none],
  #[none,some 3,none,none,some 3,none,some 3,some 2,some 1,none,some 3,none,none,some 3,none,none,some 3,none,some 3,none,none,none,some 3,none,none],
  #[none,some 4,none,none,some 4,some 0,some 4,none,none,none,some 4,none,none,some 4,none,none,some 4,none,some 4,none,none,none,some 4,none,none],
  #[none,some 5,none,none,some 5,some 1,some 5,some 4,none,none,some 5,none,none,some 5,none,none,some 5,none,some 5,none,none,none,some 5,none,none],
  #[none,some 6,none,none,some 6,some 3,some 6,none,some 5,none,some 6,none,none,some 6,none,none,some 6,none,some 6,none,none,none,some 6,none,none],
  #[none,some 7,none,some 0,some 7,none,some 7,none,none,none,some 7,none,none,some 7,none,none,some 7,none,some 7,none,none,none,some 7,none,none],
  #[none,some 8,none,some 4,some 8,some 7,some 8,none,none,none,some 8,none,none,some 8,none,none,some 8,none,some 8,none,none,none,some 8,none,none],
  #[none,some 9,none,some 5,some 9,none,some 9,some 8,none,none,some 9,none,none,some 9,none,none,some 9,none,some 9,none,none,none,some 9,none,none],
  #[none,some 10,none,some 6,some 10,none,some 10,none,some 9,none,some 10,none,none,some 10,none,none,some 10,none,some 10,none,none,none,some 10,none,none],
  #[none,some 11,some 0,none,some 11,none,some 11,none,none,none,some 11,none,none,some 11,none,none,some 11,none,some 11,none,none,none,some 11,none,none],
  #[none,some 12,some 7,some 11,some 12,none,some 12,none,none,none,some 12,none,none,some 12,none,none,some 12,none,some 12,none,none,none,some 12,none,none],
  #[none,some 13,some 8,none,some 13,some 12,some 13,none,none,none,some 13,none,none,some 13,none,none,some 13,none,some 13,none,none,none,some 13,none,none],
  #[none,some 14,some 9,none,some 14,none,some 14,some 13,none,none,some 14,none,none,some 14,none,none,some 14,none,some 14,none,none,none,some 14,none,none],
  #[none,some 15,some 10,none,some 15,none,some 15,none,some 14,none,some 15,none,none,some 15,none,none,some 15,none,some 15,none,none,none,some 15,none,none],
  #[none,some 16,none,none,some 16,none,some 16,none,none,some 0,some 16,none,none,some 16,none,none,some 16,none,some 16,none,none,none,some 16,none,none],
  #[none,some 17,none,none,some 17,none,some 17,none,some 16,some 2,some 17,none,none,some 17,none,none,some 17,none,some 17,none,none,none,some 17,none,none],
  #[none,some 18,none,none,some 18,none,some 18,some 17,none,some 3,some 18,none,none,some 18,none,none,some 18,none,some 18,none,none,none,some 18,none,none],
  #[none,some 19,none,none,some 19,some 18,some 19,none,none,some 6,some 19,none,none,some 19,none,none,some 19,none,some 19,none,none,none,some 19,none,none],
  #[none,some 20,none,some 19,some 20,none,some 20,none,none,some 10,some 20,none,none,some 20,none,none,some 20,none,some 20,none,none,none,some 20,none,none],
  #[none,some 21,some 20,none,some 21,none,some 21,none,none,some 15,some 21,none,none,some 21,none,none,some 21,none,some 21,none,none,none,some 21,none,none],
  #[some 21,some 22,none,none,some 22,none,some 22,none,none,none,some 22,none,none,some 22,none,none,some 22,none,some 22,none,none,none,some 22,none,none],
  #[none,some 23,none,none,some 23,none,some 23,none,none,none,some 23,some 22,none,some 23,none,none,some 23,none,some 23,none,none,none,some 23,none,none],
  #[none,some 24,none,none,some 24,none,some 24,none,none,none,some 24,none,some 23,some 24,none,none,some 24,none,some 24,none,none,none,some 24,none,none],
  #[none,some 25,none,none,some 25,none,some 25,none,none,none,some 25,none,none,some 25,none,none,some 25,none,some 25,none,none,none,some 25,none,some 24],
  #[none,some 26,none,none,some 26,none,some 26,none,none,none,some 26,none,none,some 26,some 25,none,some 26,none,some 26,none,none,none,some 26,none,none],
  #[none,some 27,none,none,some 27,none,some 27,none,none,none,some 27,none,none,some 27,none,some 26,some 27,none,some 27,none,none,none,some 27,none,none],
  #[none,some 28,none,none,some 28,none,some 28,none,none,none,some 28,none,none,some 28,none,none,some 28,some 27,some 28,none,none,none,some 28,none,none],
  #[none,some 29,none,none,some 29,none,some 29,none,none,none,some 29,none,none,some 29,none,none,some 29,none,some 29,some 28,none,none,some 29,none,none],
  #[none,some 30,none,none,some 30,none,some 30,none,none,none,some 30,none,none,some 30,none,none,some 30,none,some 30,none,some 29,none,some 30,none,none],
  #[none,some 31,none,none,some 31,none,some 31,none,none,none,some 31,none,none,some 31,none,none,some 31,none,some 31,none,none,none,some 31,some 25,none],
  #[none,some 32,none,none,some 32,none,some 32,none,none,none,some 32,none,none,some 32,some 31,none,some 32,none,some 32,none,none,none,some 32,some 26,none],
  #[none,some 33,none,none,some 33,none,some 33,none,none,none,some 33,none,none,some 33,none,some 32,some 33,none,some 33,none,none,none,some 33,some 27,none],
  #[none,some 34,none,none,some 34,none,some 34,none,none,none,some 34,none,none,some 34,none,none,some 34,some 33,some 34,none,none,none,some 34,some 28,none],
  #[none,some 35,none,none,some 35,none,some 35,none,none,none,some 35,none,none,some 35,none,none,some 35,none,some 35,some 34,none,none,some 35,some 29,none],
  #[none,some 36,none,none,some 36,none,some 36,none,none,none,some 36,none,none,some 36,none,none,some 36,none,some 36,none,some 35,none,some 36,some 30,none],
  #[none,some 37,none,none,some 37,none,some 37,none,none,none,some 37,none,none,some 37,none,none,some 37,none,some 37,none,none,some 31,some 37,none,none],
  #[none,some 38,none,none,some 38,none,some 38,none,none,none,some 38,none,none,some 38,none,none,some 38,none,some 38,none,some 37,none,some 38,none,none],
  #[none,some 39,none,none,some 39,none,some 39,none,none,none,some 39,none,none,some 39,none,none,some 39,none,some 39,some 38,none,none,some 39,none,none],
  #[none,some 40,none,none,some 40,none,some 40,none,none,none,some 40,none,none,some 40,some 37,none,some 40,none,some 40,none,none,some 32,some 40,none,none],
  #[none,some 41,none,none,some 41,none,some 41,none,none,none,some 41,none,none,some 41,some 38,none,some 41,none,some 41,none,some 40,none,some 41,none,none],
  #[none,some 42,none,none,some 42,none,some 42,none,none,none,some 42,none,none,some 42,some 39,none,some 42,none,some 42,some 41,none,none,some 42,none,none],
  #[none,some 43,none,none,some 43,none,some 43,none,none,none,some 43,none,none,some 43,none,some 40,some 43,none,some 43,none,none,some 33,some 43,none,none],
  #[none,some 44,none,none,some 44,none,some 44,none,none,none,some 44,none,none,some 44,none,some 41,some 44,none,some 44,none,some 43,none,some 44,none,none],
  #[none,some 45,none,none,some 45,none,some 45,none,none,none,some 45,none,none,some 45,none,some 42,some 45,none,some 45,some 44,none,none,some 45,none,none],
  #[none,some 46,none,none,some 46,none,some 46,none,none,none,some 46,none,none,some 46,none,none,some 46,some 39,some 46,none,none,none,some 46,none,none],
  #[none,some 47,none,none,some 47,none,some 47,none,none,none,some 47,none,none,some 47,none,some 46,some 47,none,some 47,none,none,none,some 47,none,none],
  #[none,some 48,none,none,some 48,none,some 48,none,none,none,some 48,none,none,some 48,none,none,some 48,none,some 48,none,none,some 30,some 48,none,none],
  #[none,some 49,none,none,some 49,none,some 49,none,none,none,some 49,none,none,some 49,some 46,none,some 49,some 42,some 49,none,none,none,some 49,none,none],
  #[none,some 50,none,none,some 50,none,some 50,none,none,none,some 50,none,none,some 50,none,none,some 50,some 43,some 50,none,none,some 34,some 50,none,none],
  #[none,some 51,none,none,some 51,none,some 51,none,none,none,some 51,none,none,some 51,none,none,some 51,none,some 51,some 50,none,some 35,some 51,none,none],
  #[none,some 52,none,none,some 52,none,some 52,none,none,none,some 52,none,none,some 52,none,none,some 52,some 44,some 52,none,some 50,none,some 52,none,none],
  #[none,some 53,none,none,some 53,none,some 53,none,none,none,some 53,none,none,some 53,some 47,some 49,some 53,some 45,some 53,some 52,some 51,some 36,some 53,some 48,none]
]

def lateTransitions : Array (Array (Option Nat)) := #[
  #[none,some 0,none,none,some 0,none,some 0,none,none,none,some 0,none,none,some 0,none,none,some 0,none,some 0,none,none,none,some 0,none,none],
  #[none,some 1,none,none,some 1,none,some 1,some 0,none,none,some 1,none,none,some 1,none,none,some 1,none,some 1,none,none,none,some 1,none,none],
  #[none,some 2,none,none,some 2,none,some 2,none,some 0,none,some 2,none,none,some 2,none,none,some 2,none,some 2,none,none,none,some 2,none,none],
  #[none,some 3,none,none,some 3,none,some 3,some 2,some 1,none,some 3,none,none,some 3,none,none,some 3,none,some 3,none,none,none,some 3,none,none],
  #[none,some 4,none,none,some 4,some 0,some 4,none,none,none,some 4,none,none,some 4,none,none,some 4,none,some 4,none,none,none,some 4,none,none],
  #[none,some 5,none,none,some 5,some 1,some 5,some 4,none,none,some 5,none,none,some 5,none,none,some 5,none,some 5,none,none,none,some 5,none,none],
  #[none,some 6,none,none,some 6,some 3,some 6,none,some 5,none,some 6,none,none,some 6,none,none,some 6,none,some 6,none,none,none,some 6,none,none],
  #[none,some 7,none,some 0,some 7,none,some 7,none,none,none,some 7,none,none,some 7,none,none,some 7,none,some 7,none,none,none,some 7,none,none],
  #[none,some 8,none,some 4,some 8,some 7,some 8,none,none,none,some 8,none,none,some 8,none,none,some 8,none,some 8,none,none,none,some 8,none,none],
  #[none,some 9,none,some 5,some 9,none,some 9,some 8,none,none,some 9,none,none,some 9,none,none,some 9,none,some 9,none,none,none,some 9,none,none],
  #[none,some 10,none,some 6,some 10,none,some 10,none,some 9,none,some 10,none,none,some 10,none,none,some 10,none,some 10,none,none,none,some 10,none,none],
  #[none,some 11,some 0,none,some 11,none,some 11,none,none,none,some 11,none,none,some 11,none,none,some 11,none,some 11,none,none,none,some 11,none,none],
  #[none,some 12,some 7,some 11,some 12,none,some 12,none,none,none,some 12,none,none,some 12,none,none,some 12,none,some 12,none,none,none,some 12,none,none],
  #[none,some 13,some 8,none,some 13,some 12,some 13,none,none,none,some 13,none,none,some 13,none,none,some 13,none,some 13,none,none,none,some 13,none,none],
  #[none,some 14,some 9,none,some 14,none,some 14,some 13,none,none,some 14,none,none,some 14,none,none,some 14,none,some 14,none,none,none,some 14,none,none],
  #[none,some 15,some 10,none,some 15,none,some 15,none,some 14,none,some 15,none,none,some 15,none,none,some 15,none,some 15,none,none,none,some 15,none,none],
  #[none,some 16,none,none,some 16,none,some 16,none,none,some 0,some 16,none,none,some 16,none,none,some 16,none,some 16,none,none,none,some 16,none,none],
  #[none,some 17,none,none,some 17,none,some 17,none,some 16,some 2,some 17,none,none,some 17,none,none,some 17,none,some 17,none,none,none,some 17,none,none],
  #[none,some 18,none,none,some 18,none,some 18,some 17,none,some 3,some 18,none,none,some 18,none,none,some 18,none,some 18,none,none,none,some 18,none,none],
  #[none,some 19,none,none,some 19,some 18,some 19,none,none,some 6,some 19,none,none,some 19,none,none,some 19,none,some 19,none,none,none,some 19,none,none],
  #[none,some 20,none,some 19,some 20,none,some 20,none,none,some 10,some 20,none,none,some 20,none,none,some 20,none,some 20,none,none,none,some 20,none,none],
  #[none,some 21,some 20,none,some 21,none,some 21,none,none,some 15,some 21,none,none,some 21,none,none,some 21,none,some 21,none,none,none,some 21,none,none],
  #[some 21,some 22,none,none,some 22,none,some 22,none,none,none,some 22,none,none,some 22,none,none,some 22,none,some 22,none,none,none,some 22,none,none],
  #[none,some 23,none,none,some 23,none,some 23,none,none,none,some 23,some 22,none,some 23,none,none,some 23,none,some 23,none,none,none,some 23,none,none],
  #[none,some 24,none,none,some 24,none,some 24,none,none,none,some 24,none,some 23,some 24,none,none,some 24,none,some 24,none,none,none,some 24,none,none],
  #[none,some 25,none,none,some 25,none,some 25,none,none,none,some 25,none,none,none,none,none,some 25,none,some 25,none,none,none,some 25,none,some 24],
  #[none,some 26,none,none,some 26,none,some 26,none,none,none,some 26,none,none,none,some 25,none,some 26,none,some 26,none,none,none,some 26,none,none],
  #[none,some 27,none,none,some 27,none,some 27,none,none,none,some 27,none,none,none,none,some 26,some 27,none,some 27,none,none,none,some 27,none,none],
  #[none,some 28,none,none,some 28,none,some 28,none,none,none,some 28,none,none,none,none,none,some 28,some 27,some 28,none,none,none,some 28,none,none],
  #[none,some 29,none,none,some 29,none,some 29,none,none,none,some 29,none,none,none,none,none,some 29,none,some 29,some 28,none,none,some 29,none,none],
  #[none,some 30,none,none,some 30,none,some 30,none,none,none,some 30,none,none,none,none,none,some 30,none,some 30,none,some 29,none,some 30,none,none],
  #[none,some 31,none,none,some 31,none,some 31,none,none,none,some 31,none,none,none,none,none,some 31,none,some 31,none,none,none,some 31,some 25,none],
  #[none,some 32,none,none,some 32,none,some 32,none,none,none,some 32,none,none,none,some 31,none,some 32,none,some 32,none,none,none,some 32,some 26,none],
  #[none,some 33,none,none,some 33,none,some 33,none,none,none,some 33,none,none,none,none,some 32,some 33,none,some 33,none,none,none,some 33,some 27,none],
  #[none,some 34,none,none,some 34,none,some 34,none,none,none,some 34,none,none,none,none,none,some 34,some 33,some 34,none,none,none,some 34,some 28,none],
  #[none,some 35,none,none,some 35,none,some 35,none,none,none,some 35,none,none,none,none,none,some 35,none,some 35,some 34,none,none,some 35,some 29,none],
  #[none,some 36,none,none,some 36,none,some 36,none,none,none,some 36,none,none,none,none,none,some 36,none,some 36,none,some 35,none,some 36,some 30,none],
  #[none,some 37,none,none,some 37,none,some 37,none,none,none,some 37,none,none,none,none,none,some 37,none,some 37,none,none,some 31,some 37,none,none],
  #[none,some 38,none,none,some 38,none,some 38,none,none,none,some 38,none,none,none,none,none,some 38,none,some 38,none,some 37,none,some 38,none,none],
  #[none,some 39,none,none,some 39,none,some 39,none,none,none,some 39,none,none,none,none,none,some 39,none,some 39,some 38,none,none,some 39,none,none],
  #[none,some 40,none,none,some 40,none,some 40,none,none,none,some 40,none,none,none,some 37,none,some 40,none,some 40,none,none,some 32,some 40,none,none],
  #[none,some 41,none,none,some 41,none,some 41,none,none,none,some 41,none,none,none,some 38,none,some 41,none,some 41,none,some 40,none,some 41,none,none],
  #[none,some 42,none,none,some 42,none,some 42,none,none,none,some 42,none,none,none,some 39,none,some 42,none,some 42,some 41,none,none,some 42,none,none],
  #[none,some 43,none,none,some 43,none,some 43,none,none,none,some 43,none,none,none,none,some 40,some 43,none,some 43,none,none,some 33,some 43,none,none],
  #[none,some 44,none,none,some 44,none,some 44,none,none,none,some 44,none,none,none,none,some 41,some 44,none,some 44,none,some 43,none,some 44,none,none],
  #[none,some 45,none,none,some 45,none,some 45,none,none,none,some 45,none,none,none,none,some 42,some 45,none,some 45,some 44,none,none,some 45,none,none],
  #[none,some 46,none,none,some 46,none,some 46,none,none,none,some 46,none,none,none,none,none,some 46,some 39,some 46,none,none,none,some 46,none,none],
  #[none,some 47,none,none,some 47,none,some 47,none,none,none,some 47,none,none,none,none,some 46,some 47,none,some 47,none,none,none,some 47,none,none],
  #[none,some 48,none,none,some 48,none,some 48,none,none,none,some 48,none,none,none,none,none,some 48,none,some 48,none,none,some 30,some 48,none,none],
  #[none,some 49,none,none,some 49,none,some 49,none,none,none,some 49,none,none,none,some 46,none,some 49,some 42,some 49,none,none,none,some 49,none,none],
  #[none,some 50,none,none,some 50,none,some 50,none,none,none,some 50,none,none,none,none,none,some 50,some 43,some 50,none,none,some 34,some 50,none,none],
  #[none,some 51,none,none,some 51,none,some 51,none,none,none,some 51,none,none,none,none,none,some 51,none,some 51,some 50,none,some 35,some 51,none,none],
  #[none,some 52,none,none,some 52,none,some 52,none,none,none,some 52,none,none,none,none,none,some 52,some 44,some 52,none,some 50,none,some 52,none,none],
  #[none,some 53,none,none,some 53,none,some 53,none,none,none,some 53,none,none,none,some 47,some 49,some 53,some 45,some 53,some 52,some 51,some 36,some 53,some 48,none]
]

def acceptsNode : Array Bool := #[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

def refinementConfig (late : Bool) (masks : Array (List Nat)) : Config where
  marks := 25
  next := fun u x =>
    let table := if late then lateTransitions else allTransitions
    ((table[u]?.getD #[])[x]?).getD none
  accepts := fun u => acceptsNode[u]?.getD false
  goodCut := fun f k j => k == 0 || (masks[j]?.getD []).contains (maskOf f k)

def refinementStart : Nat := 53

end Bellman.SO2.S27.OrderCover
