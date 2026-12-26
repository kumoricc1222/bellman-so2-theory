param([int]$Start = 0, [int]$Stop = 190)
$ErrorActionPreference = "Stop"
$root = (Resolve-Path (Join-Path $PSScriptRoot "../..")).Path
Push-Location $root
try {
    $env:LEAN_NUM_THREADS = "1"
    $logs = Join-Path $PSScriptRoot "logs"
    New-Item -ItemType Directory -Force $logs | Out-Null
    foreach ($i in $Start..$Stop | Where-Object { $_ % 10 -eq 0 }) {
        $source = "Bellman/RightPilot/RefinedLargeData$i.lean"
        $target = ".lake/build/lib/lean/Bellman/RightPilot/RefinedLargeData$i.olean"
        $log = Join-Path $logs "batch$i.log"
        $timer = [Diagnostics.Stopwatch]::StartNew()
        & lake build "Bellman.RightPilot.RefinedLargeData$i" *> $log
        $code = $LASTEXITCODE
        $timer.Stop()
        $sha = (Get-FileHash -Algorithm SHA256 -LiteralPath $source).Hash
        "batch=$i exit=$code seconds=$($timer.Elapsed.TotalSeconds) sha256=$sha target=$target" |
            Tee-Object -FilePath (Join-Path $logs "receipts.txt") -Append
        if ($code -ne 0) { throw "Lean failed for $source. See $log" }
    }
}
finally { Pop-Location }
