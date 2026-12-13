# Clock drift on the stock-ext4 configuration: measured 2026-12-06 (16:11-16:12 UTC)

Machine: EC2 m7a.4xlarge (AMD EPYC 9R14), kernel 7.0.0-1014-aws, clock source
`tsc` (also available: kvm-clock, hpet, acpi_pm), chronyd 4.8 the only time
daemon, up since 2026-11-06. Re-run with
`go test -count=1 -v ./clockdrift/` from `examples/` (`CLOCKDRIFT_SECONDS=N`
for the sampling length; `-short` is 5 s). Read-only: adjtimex with modes = 0,
clock_gettime, `chronyc -n tracking`.

| Quantity | Value | Test |
|---|---|---|
| adjtimex state | 0 (TIME_OK) | TestDriftAdjtimex |
| freq | 327291 = +4.994 ppm | TestDriftAdjtimex |
| tick | 10000 us (nominal; ADJ_TICK range 9000..11000) | TestDriftAdjtimex |
| status | 0x0: STA_UNSYNC clear (synced), STA_PLL clear | TestDriftAdjtimex |
| maxerror / esterror | 83 us / 1 us | TestDriftAdjtimex |
| tolerance | 32768000 = 500 ppm (= MAXFREQ) | TestDriftAdjtimex |
| CLOCK_MONOTONIC vs CLOCK_MONOTONIC_RAW, 60 s | +4.995 ppm | TestDriftMonotonicVsRaw |
| same, per 1 s interval | +4.585 .. +5.308 ppm | TestDriftMonotonicVsRaw |
| chronyc Frequency (raw oscillator vs NTP) | 4.994 ppm slow | TestDriftChrony |
| chronyc Residual freq / Skew | +0.000 ppm / 0.007 ppm | TestDriftChrony |
| chronyc System time | 0.19 us fast of NTP time | TestDriftChrony |
| NTP reference | 169.254.169.123 (Amazon Time Sync), +/- 85 us | `chronyc sources` |
| CLOCK_BOOTTIME - CLOCK_MONOTONIC | 185 ns (no suspension in 30 days) | TestDriftSuspend |

The MONOTONIC-RAW rate (+4.995 ppm) is chronyd's correction of the 4.994 ppm
slow oscillator: the kernel's `freq` word and the measured rate agree to
0.001 ppm. After correction, CLOCK_MONOTONIC's error against the NTP
reference is the residual, 0.000 +/- 0.007 ppm.

Not measured (configuration, read from files): the stock-ext4 configuration's chrony.conf sets no
`maxslewrate`, so chronyd's default 83333.333 ppm applies, and chronyd sets
the rate through ADJ_TICK | ADJ_FREQUENCY (range +/-10%). See doc.go.
