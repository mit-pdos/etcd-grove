// Package clockdrift explains, by a small Go program, the environment
// assumption on clock drift that the lease-timing statements make (planned:
// `Clock.EnvAssumption`, with `DriftOk` and the constant `rho`), in the format
// of the extension semantics examples (examples/osfs/semantics/doc.go): the
// decision, the Lean names, the outcome allowed or excluded, and the evidence
// for each part, marked measured, cited, or assumed. Nothing calls the
// function below and no Goose translation or proof covers this package;
// drift_test.go runs the measurements (results.md: the numbers, 2026-12-06).
//
// Every claim is about the target stock-ext4 configuration: Linux 7.0
// (7.0.0-1014-aws), x86-64, an EC2 m7a.4xlarge (AMD EPYC 9R14) with clock
// source tsc, chronyd 4.8 as the only time daemon (Ubuntu's chrony.conf, with
// /etc/chrony/conf.d/00-cpc.conf's `server 169.254.169.123 prefer iburst
// minpoll 4 maxpoll 4`; no maxslewrate line).
//
// # Decision
//
// There is a non-decreasing real-time labelling τ of all clock readings of an
// execution such that, for each machine, any two CLOCK_MONOTONIC readings
// c1 ≤ c2 within one boot satisfy
//
//	(1-rho)·(τ2-τ1) ≤ c2-c1 ≤ (1+rho)·(τ2-τ1)
//
// with rho a named constant (proposed: 500 ppm; recommendation below).
//
// Lean (planned names): `rho`; `DriftOk τ rho` (the inequality for every pair
// of readings of one machine in one boot); `Clock.EnvAssumption` (∃ τ,
// non-decreasing, with DriftOk), a hypothesis of the lease-timing statements.
//
// # What sets CLOCK_MONOTONIC's rate on Linux (cited)
//
// CLOCK_MONOTONIC and CLOCK_MONOTONIC_RAW read the same clock source (the
// TSC on the stock-ext4 configuration). The raw clock converts it with the clock source's calibrated
// multiplier only: "completely un-modified by ntp" (kernel/time/timekeeping.c,
// ktime_get_raw_ts64; timekeeping_adjust applies the NTP multiplier change to
// tk->tkr_mono only, not tkr_raw). CLOCK_MONOTONIC (and CLOCK_REALTIME, which
// shares tkr_mono) runs at the NTP-corrected rate; only steps (settimeofday,
// ADJ_SETOFFSET) move CLOCK_REALTIME without moving CLOCK_MONOTONIC. So
//
//	rate(MONOTONIC) vs real time = (1 + oscillator error) · (1 + NTP correction)
//
// and the NTP correction is set by adjtimex(2) (kernel/time/ntp.c):
//   - ntp_update_frequency: second_length = tick_usec·NSEC_PER_USEC·USER_HZ
//     (shifted) + ntp_tick_adj + time_freq. Both the tick and the frequency
//     enter it.
//   - MAXFREQ = 500000 ns/s = 500 ppm (include/linux/timex.h, MAXFREQ,
//     MAXFREQ_SCALED; read in this machine's headers,
//     /usr/src/linux-headers-7.0.0-1014-aws). process_adjtimex_modes
//     (ADJ_FREQUENCY) and ntp_update_offset clamp time_freq to
//     ±MAXFREQ_SCALED. This bounds the frequency word only.
//   - ADJ_TICK: timekeeping_validate_timex refuses a tick outside
//     900000/USER_HZ .. 1100000/USER_HZ ("if the quartz is off by more than
//     10% then something is VERY wrong!"): with USER_HZ = 100, tick in
//     9000..11000 us against 10000 nominal, a ±10% rate change, which no
//     MAXFREQ clamp touches. Every mode needs CAP_SYS_TIME (same function).
//   - ADJ_OFFSET with STA_PLL (the kernel PLL): ntp_update_offset clamps the
//     offset to ±MAXPHASE (500 ms) and the frequency to ±MAXFREQ, but the
//     phase is slewed out by second_overflow's off_chunk = offset >>
//     (SHIFT_PLL + time_constant) per second, SHIFT_PLL = 2 and time_constant
//     ≥ 0 under STA_NANO: up to 125 ms in one second, a 12.5% rate change on
//     top of time_freq. MAXPHASE/MAXFREQ do NOT bound the slew to 500 ppm.
//   - ADJ_ADJTIME (adjtime(3)): second_overflow slews time_adjust by at most
//     MAX_TICKADJ = 500 us per second (500 ppm).
//   - timekeeping_adjust only warns ("Adjusting %s more than 11%%") when the
//     multiplier moves past the clock source's maxadj; it does not clamp.
//
// So the kernel guarantees no 500 ppm bound: a CAP_SYS_TIME process may set
// a rate error of about ±(10% + 500 ppm + 500 ppm + 12.5%).
//
// The citations of kernel/time/{ntp,timekeeping}.c are of the mainline source
// (github.com/torvalds/linux, master, read 2026-12-06), not of the 7.0 tree
// (only headers are installed on the stock-ext4 configuration); this code has not changed in substance
// for many releases, but the line-level match to 7.0 is unverified. The
// constants (MAXFREQ, MAXPHASE, SHIFT_PLL = 2, MAXTC = 10) were read on the stock-ext4 configuration.
//
// # What chronyd does on the stock-ext4 configuration (cited)
//
// chronyd is the writer of the NTP state on the stock-ext4 configuration, and it uses ADJ_TICK:
// chrony's sys_linux.c set_frequency splits a frequency into a tick bias and
// a freq word (txc.modes = ADJ_TICK | ADJ_FREQUENCY; max_tick_bias =
// nominal_tick / 10, "sys_adjtimex() in the kernel bounds this to 10%"), so
// its driver's range is ±100000 ppm. It corrects offsets by slewing (a
// temporary frequency change) at up to maxslewrate, default 83333.333 ppm
// (chrony.conf(5), maxslewrate, chrony 4.8); `makestep 1 3` steps (which
// leaves CLOCK_MONOTONIC alone) only offsets over 1 s in the first 3 updates.
// So with the stock-ext4 configuration's chrony.conf, chronyd itself may move CLOCK_MONOTONIC's rate by
// up to 8.3% while it slews out an offset (after a VM pause, a source change,
// a bad sample). Route (a)'s "no ADJ_TICK use" is false on the stock-ext4 configuration as configured.
//
// # Measured on the stock-ext4 configuration (2026-12-06, drift_test.go; results.md)
//
//   - adjtimex, modes = 0 (TestDriftAdjtimex): freq = 327291 = +4.994 ppm,
//     tick = 10000 (no tick bias), status = 0 (STA_UNSYNC clear: synced;
//     STA_PLL clear: the kernel PLL unused), maxerror 83 us, esterror 1 us,
//     state TIME_OK.
//   - CLOCK_MONOTONIC against CLOCK_MONOTONIC_RAW over 60 s, sampled each
//     second (TestDriftMonotonicVsRaw): +4.995 ppm overall, per second
//     +4.585 .. +5.308 ppm (the spread is read latency, ~0.4 us/s).
//   - chronyc tracking (TestDriftChrony): the raw clock is 4.994 ppm slow
//     against the NTP reference (the Amazon Time Sync Service,
//     169.254.169.123, stratum 1, 85 us bound); residual freq 0.000 ppm, skew
//     0.007 ppm; system time within 0.5 us of NTP time.
//   - CLOCK_BOOTTIME - CLOCK_MONOTONIC = 185 ns after 30 days up
//     (TestDriftSuspend): no suspension this boot.
//
// So on the stock-ext4 configuration, in steady state, the oscillator's error is ~5 ppm, chronyd
// corrects it, and CLOCK_MONOTONIC runs within ~0.01 ppm of real time (as
// far as the NTP reference is real time): 50000x under 500 ppm.
//
// # Excluded (by the assumption, not by the kernel)
//
//   - an ADJ_TICK setting, or a tick plus freq (chronyd's slew), that moves
//     CLOCK_MONOTONIC's rate beyond rho: possible on the stock-ext4 configuration (chronyd's default
//     maxslewrate is 83333 ppm); not seen in the measurement. Assumed.
//   - an uncorrected oscillator error beyond rho (chronyd not running, or not
//     synced, STA_UNSYNC set, with a raw clock off by more than rho):
//     measured 5 ppm on the stock-ext4 configuration; nothing guarantees it on another machine. Assumed.
//   - manual frequency settings (adjtimex -f/-t, ntpd/ptp4l/phc2sys next to
//     chronyd, a kernel PLL with a short time constant): no other writer runs
//     on the stock-ext4 configuration (measured: pgrep finds chronyd only). Assumed.
//   - a suspension within one boot (CLOCK_MONOTONIC stops; real time does
//     not): measured none on the stock-ext4 configuration so far. Assumed.
//   - a VM pause the guest does not see (the TSC stops or jumps): assumed.
//
// # Decision on rho (Upamanyu, etcd-grove#90 7461295694, 2026-12-06)
//
// rho = 10% (100000 ppm), with the stock-ext4 configuration unchanged: the range in which chronyd itself sets
// CLOCK_MONOTONIC's rate (ADJ_TICK ±10%), which bounds its default maxslewrate (83333 ppm) on top of
// the oscillator's error. The stock-ext4 configuration's chrony.conf is not changed. Still ASSUMED: chronyd is the only adjtimex
// writer, no kernel PLL beyond chronyd's use, no suspension within a boot, and each machine's
// oscillator error plus chronyd's correction stays within rho. The lease margin follows,
// ⌈2ρ/(1−ρ)⌉ = 222223 ppm. rho is one named constant: a tighter value (a slew cap on the stock-ext4 configuration, or a
// measured bound) is a one-line change of it and of the workload's margin, with no re-proof.
//
// The analysis below led to the decision (its recommendation, 1000 ppm with a slew cap of 500 on the stock-ext4 configuration,
// was not taken: it changes the target configuration).
//
// # Analysis of rho
//
// The kernel bound (~22.6%) is useless for leases and chronyd's default
// (~8.3%) nearly so, so the assumption is necessarily about the deployment.
// Recommended: route (a) with a deployment clause and headroom, i.e.
//
//	rho = 1000 ppm, Clock.EnvAssumption stated as ASSUMED, its scope being:
//	chronyd is the only adjtimex writer and is configured with
//	`maxslewrate 500` (a line added to the stock-ext4 configuration's chrony.conf), STA_PLL unused, no
//	suspension within a boot, and each machine's raw oscillator error
//	(chronyd's "Frequency") is at most 400 ppm.
//
// Then |rate - 1| ≤ 400 (oscillator, uncorrected worst case) + 500 (slew) +
// residual (measured 0.007 ppm) < 1000 ppm. The measured case (5 ppm, 0.007
// ppm after correction) leaves 200x headroom; the oscillator clause leaves
// ~80x over the measured 5 ppm (typical quartz/TSC calibration errors are
// tens of ppm). 500 ppm alone has no headroom once a 500 ppm slew limit is
// added to any oscillator error, and as-configured the stock-ext4 configuration has no slew limit.
// If the stock-ext4 configuration's chrony.conf cannot change, the honest rho is 0.1 (100000 ppm,
// chronyd's driver range = the kernel's ADJ_TICK range), still assumed for
// the other clauses; costly for leases (a 10 s lease needs a 1 s margin).
// rho stays a named constant either way, so a statement over it is reused.
//
// # The uptime bound (Upamanyu, etcd-grove#90 7543894695, 2026-12-09)
//
// Decision: every reading's CLOCK_MONOTONIC value is positive and below 2^60
// ns, about 36.5 years (tightened from 2^62, about 146 years).
//
// Lean: `Clock.ReadingCond`'s `0 < sint.Z mono ∧ sint.Z mono < 2 ^ 60`
// (GooseLang/Ext/Clock/EnvAssumption.lean); its sanity fact
// `Clock.reading_exists` (EnvFacts.lean) allows a reading from every state
// whose boot's clock stays below the bound. Go: MaxMonoNs below.
//
// Why: Go keeps the monotonic reading in a time.Time only when it is nonzero
// (time.Now), and the lease code's arithmetic on it must stay in int64: the
// lease cache's deadline (a reading plus at most ~7.8e17 ns), and lessor.Promote's
// piled-up expiries (fewer than 2^42 leases refreshed at 750/s, ~5.86e18 ns, on
// top of a reading and the loop's elapsed time, each below 2^60: ~9.19e18 <
// 2^63, etcd-grove#90 7541382655).
//
// Allowed: any machine up for less than ~36.5 years since its boot, with
// CLOCK_MONOTONIC counting from (near) zero at boot.
//
// Excluded:
//   - a machine up for 36.5 years or more without a reboot: assumed.
//   - a CLOCK_MONOTONIC far from the time since boot: a time namespace
//     (time_namespaces(7)) with a CLOCK_MONOTONIC offset at or past 2^60 ns,
//     or one making it non-positive. The robustness harness runs machines as
//     network namespaces only (examples/lib/robust), with no time namespace
//     offset. Assumed.
//
// Evidence: cited, clock_gettime(2): on Linux, CLOCK_MONOTONIC's "unspecified
// point in the past" is the system's boot, and it does not count suspended
// time (so it is at most the uptime). Measured on the stock-ext4 configuration (TestUptimeBound,
// 2026-12-09; up since 2026-11-06, results.md): CLOCK_MONOTONIC =
// 2822426978951655 ns = 0.089 years, CLOCK_BOOTTIME 360 ns ahead (no
// suspension); the bound is 36.53 years.
package clockdrift

// MaxMonoNs is S3's uptime bound, 2^60 ns (Lean: `Clock.ReadingCond`):
// every CLOCK_MONOTONIC reading is in (0, MaxMonoNs).
const MaxMonoNs int64 = 1 << 60

// RhoPPM is the decided value of the Lean constant `rho`, in ppm (10%).
const RhoPPM = 100000.0

// LeaseHeld illustrates the decision. A lease holder starts a lease of ttl
// at its own CLOCK_MONOTONIC reading start and believes it held while its
// clock shows less than ttl·(1-rho) elapsed. Under DriftOk, its reading
// c2-c1 < ttl·(1-rho) implies real time τ2-τ1 ≤ (c2-c1)/(1-rho) < ttl:
// the lease has really not expired.
//
// Allowed: with rho = 10% and a 10 s lease, the holder believes the lease
// held while its clock reads below 9 s, i.e. less than 9/(1-0.1) = 10 s of
// real time; on the stock-ext4 configuration as measured (0.007 ppm after chronyd's correction) the
// real time is within 70 ns of the reading, so the 1 s given up is the price
// of assuming only chronyd's range.
//
// Excluded (assumed, not guaranteed by Linux): chronyd slewing a 0.5 s offset
// at its default 83333 ppm, during which 6 s of real time reads as about 6.5 s
// or 5.5 s on CLOCK_MONOTONIC; an operator's `adjtimex -t 9000` (tick -10%),
// under which the holder's clock reads 9 s when 10 s have passed, and it
// holds an expired lease.
func LeaseHeld(start, nowMono, ttlNs int64) bool {
	const rho = RhoPPM / 1e6
	return float64(nowMono-start) < float64(ttlNs)*(1-rho)
}
