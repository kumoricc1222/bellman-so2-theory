param([int]$Start = 0, [int]$End = 8)

if ($Start -lt 0 -or $End -gt 8 -or $Start -gt $End) { throw 'Expected 0 ≤ Start ≤ End ≤ 8' }
$root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$logs = Join-Path $root '.lake/rightpilot/continue25_large'
New-Item -ItemType Directory -Force $logs | Out-Null
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location $root
try {
  $env:LEAN_NUM_THREADS = '1'
  for ($i = $Start; $i -le $End; $i++) {
    $module = "Bellman.RightPilot.Continue25.SweepCheck$i"
    $log = Join-Path $logs "SweepCheck$i-build.log"
    Write-Output "START $module $(Get-Date -Format o)"
    lake --log-level=error build "+$module" *> $log
    $code = $LASTEXITCODE
    $file = Join-Path $root "Bellman/RightPilot/Continue25/SweepCheck$i.lean"
    $digest = (Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash
    Add-Content -LiteralPath (Join-Path $logs 'receipts.txt') -Value "$(Get-Date -Format o) $module exit=$code sha256=$digest"
    Write-Output "END $module exit=$code $(Get-Date -Format o)"
    if ($code -ne 0) { Get-Content $log | Select-Object -First 60; exit $code }
  }
} finally {
  $env:LEAN_NUM_THREADS = $oldThreads
  Pop-Location
}
