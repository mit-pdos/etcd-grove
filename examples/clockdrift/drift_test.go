//go:build linux

package clockdrift

import (
	"math"
	"os"
	"os/exec"
	"strconv"
	"testing"
	"time"

	"golang.org/x/sys/unix"
)

// TestDriftAdjtimex reads the kernel's NTP state with adjtimex(2), modes = 0
// (read-only: no mode bit set, so no CAP_SYS_TIME is needed and nothing
// changes). Never set a mode here.
func TestDriftAdjtimex(t *testing.T) {
	var tx unix.Timex // Modes = 0
	state, err := unix.Adjtimex(&tx)
	if err != nil {
		t.Fatalf("adjtimex: %v", err)
	}
	var uts unix.Utsname
	_ = unix.Uname(&uts)
	t.Logf("kernel %s", unix.ByteSliceToString(uts.Release[:]))
	t.Logf("adjtimex state=%d (TIME_OK=0, TIME_ERROR=5)", state)
	// freq: ppm scaled by 2^16. tick: us per USER_HZ (=100) tick, nominal 10000.
	t.Logf("freq=%d (%.3f ppm)  tick=%d us (nominal %d; ADJ_TICK range %d..%d)",
		tx.Freq, float64(tx.Freq)/65536, tx.Tick, nominalTick, 900000/userHZ, 1100000/userHZ)
	t.Logf("status=%#x  STA_UNSYNC=%v STA_PLL=%v STA_FLL=%v STA_NANO=%v",
		tx.Status, tx.Status&unix.STA_UNSYNC != 0, tx.Status&unix.STA_PLL != 0,
		tx.Status&unix.STA_FLL != 0, tx.Status&unix.STA_NANO != 0)
	t.Logf("maxerror=%d us  esterror=%d us  offset=%d  constant=%d  tolerance=%d (%.0f ppm)",
		tx.Maxerror, tx.Esterror, tx.Offset, tx.Constant, tx.Tolerance, float64(tx.Tolerance)/65536)
	// CLOCK_MONOTONIC's rate against the raw clock source: tick bias plus
	// freq (ntp_update_frequency's second_length). chronyd folds its slew
	// into these two; the kernel PLL's phase chunk is off unless STA_PLL.
	tickPPM := float64(tx.Tick-nominalTick) / nominalTick * 1e6
	totalPPM := tickPPM + float64(tx.Freq)/65536
	t.Logf("tick bias %+.1f ppm + freq %+.3f ppm = %+.3f ppm (CLOCK_MONOTONIC vs CLOCK_MONOTONIC_RAW)",
		tickPPM, float64(tx.Freq)/65536, totalPPM)
	if math.Abs(totalPPM) > RhoPPM {
		t.Errorf("kernel frequency correction %+.3f ppm beyond rho = %.0f ppm", totalPPM, RhoPPM)
	}
}

const (
	userHZ      = 100
	nominalTick = 1000000 / userHZ
)

func now(clk int32) int64 {
	var ts unix.Timespec
	if err := unix.ClockGettime(clk, &ts); err != nil {
		panic(err)
	}
	return ts.Nano()
}

// sample reads CLOCK_MONOTONIC between two CLOCK_MONOTONIC_RAW reads and
// returns the raw midpoint with it.
func sample() (raw, mono int64) {
	r1 := now(unix.CLOCK_MONOTONIC_RAW)
	m := now(unix.CLOCK_MONOTONIC)
	r2 := now(unix.CLOCK_MONOTONIC_RAW)
	return (r1 + r2) / 2, m
}

// TestDriftMonotonicVsRaw measures the rate of CLOCK_MONOTONIC against
// CLOCK_MONOTONIC_RAW, sampled every second for CLOCKDRIFT_SECONDS seconds
// (default 60; 5 with -short). Both are read from the same clock source (the
// TSC on the stock-ext4 configuration), so the difference is the NTP correction alone; the oscillator's
// own error against real time is chronyd's estimate (TestDriftChrony).
func TestDriftMonotonicVsRaw(t *testing.T) {
	n := 60
	if s, err := strconv.Atoi(os.Getenv("CLOCKDRIFT_SECONDS")); err == nil && s > 0 {
		n = s
	} else if testing.Short() {
		n = 5
	}
	raw0, mono0 := sample()
	pr, pm := raw0, mono0
	minP, maxP := math.Inf(1), math.Inf(-1)
	for i := 1; i <= n; i++ {
		time.Sleep(time.Second)
		r, m := sample()
		ppm := (float64(m-pm) - float64(r-pr)) / float64(r-pr) * 1e6
		minP, maxP = math.Min(minP, ppm), math.Max(maxP, ppm)
		t.Logf("s=%2d  dt_raw=%d ns  mono-raw=%+.3f ppm", i, r-pr, ppm)
		pr, pm = r, m
	}
	total := (float64(pm-mono0) - float64(pr-raw0)) / float64(pr-raw0) * 1e6
	t.Logf("over %d s: mono-raw = %+.3f ppm; per-second min %+.3f, max %+.3f ppm", n, total, minP, maxP)
	if math.Abs(total) > RhoPPM || math.Abs(minP) > RhoPPM || math.Abs(maxP) > RhoPPM {
		t.Errorf("CLOCK_MONOTONIC against CLOCK_MONOTONIC_RAW beyond rho = %.0f ppm", RhoPPM)
	}
}

// TestDriftSuspend logs CLOCK_BOOTTIME - CLOCK_MONOTONIC: the time this boot
// has spent suspended, during which CLOCK_MONOTONIC stops while real time
// goes on (a drift of -100% over the suspension).
func TestDriftSuspend(t *testing.T) {
	m1 := now(unix.CLOCK_MONOTONIC)
	b := now(unix.CLOCK_BOOTTIME)
	m2 := now(unix.CLOCK_MONOTONIC)
	t.Logf("CLOCK_MONOTONIC = %.3f s since boot; CLOCK_BOOTTIME - CLOCK_MONOTONIC = %d ns (time suspended)",
		float64(m1)/1e9, b-(m1+m2)/2)
}

// TestUptimeBound checks S3's uptime bound on this machine: CLOCK_MONOTONIC
// is positive and below MaxMonoNs = 2^60 ns (Lean: `Clock.ReadingCond`'s
// `0 < sint.Z mono ∧ sint.Z mono < 2 ^ 60`), and logs the margin in years.
func TestUptimeBound(t *testing.T) {
	m := now(unix.CLOCK_MONOTONIC)
	if !(0 < m && m < MaxMonoNs) {
		t.Fatalf("CLOCK_MONOTONIC = %d ns outside (0, 2^60)", m)
	}
	const year = 365.25 * 24 * 3600 * 1e9
	t.Logf("CLOCK_MONOTONIC = %d ns = %.4f years; bound 2^60 ns = %.2f years",
		m, float64(m)/year, float64(MaxMonoNs)/year)
}

// TestDriftChrony records chronyd's estimate of the oscillator's error
// against its NTP reference (read-only `chronyc -n tracking`), if chronyc is
// installed and chronyd runs: "Frequency" is the raw clock's rate error that
// chronyd corrects, "Residual freq" and "Skew" what remains and its bound.
func TestDriftChrony(t *testing.T) {
	p, err := exec.LookPath("chronyc")
	if err != nil {
		t.Skip("chronyc not installed")
	}
	out, err := exec.Command(p, "-n", "tracking").CombinedOutput()
	if err != nil {
		t.Skipf("chronyc tracking: %v: %s", err, out)
	}
	t.Logf("chronyc -n tracking:\n%s", out)
}
