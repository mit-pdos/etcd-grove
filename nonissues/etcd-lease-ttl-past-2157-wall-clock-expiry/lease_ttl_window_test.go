// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package lease

import (
	"errors"
	"os"
	"strings"
	"testing"
	"time"
	"unsafe"

	"go.uber.org/zap"
)

// monoWindowEndUnix is the first wall time (Unix seconds) whose seconds since
// 1885-01-01 no longer fit the 33 bits time.Time packs them in with a
// monotonic reading: 2157-03-16T12:56:32Z. Time.Add drops the monotonic
// reading of a result past it (go1.27.3 time.go, addSec).
const monoWindowEndUnix = 5907646592

func hasMono(t time.Time) bool { return strings.Contains(t.String(), " m=") }

func leaseExpiry(l *Lease) time.Time {
	l.expiryMu.RLock()
	defer l.expiryMu.RUnlock()
	return l.expiry
}

// wallStepped returns the reading time.Now would give right after the wall
// clock is stepped forward by d (whole seconds): the same monotonic reading,
// the wall clock d later. Go builds no such value itself, so it is set in the
// packed representation (wall: hasMonotonic | 33-bit seconds since 1885 |
// 30-bit nanoseconds; ext: monotonic nanoseconds).
func wallStepped(t *testing.T, now time.Time, d time.Duration) time.Time {
	const hasMonotonic = 1 << 63
	const nsecShift = 30
	if !hasMono(now) || d%time.Second != 0 {
		t.Fatalf("wallStepped needs a monotonic reading and whole seconds")
	}
	s := now
	w := (*uint64)(unsafe.Pointer(&s))
	sec := (*w << 1) >> (nsecShift + 1)
	sec += uint64(d / time.Second)
	if sec>>33 != 0 {
		t.Fatalf("step leaves the monotonic window")
	}
	*w = *w&(1<<nsecShift-1) | sec<<nsecShift | hasMonotonic
	if s.Sub(now) != 0 || s.Round(0).Sub(now.Round(0)) != d {
		t.Fatalf("wallStepped: mono diff %v, wall diff %v", s.Sub(now), s.Round(0).Sub(now.Round(0)))
	}
	return s
}

// TestLeaseExpiryKeepsMonotonicReading: every lease the lessor grants keeps a
// monotonic reading in its expiry, so that its expiry does not follow the wall
// clock. A TTL accepted by Grant (<= MaxLeaseTTL) whose expiry passes 2157
// loses it.
func TestLeaseExpiryKeepsMonotonicReading(t *testing.T) {
	lg := zap.NewNop()
	dir, be := NewTestBackend(t)
	defer os.RemoveAll(dir)
	defer be.Close()

	le := newLessor(lg, be, clusterLatest(), LessorConfig{MinLeaseTTL: minLeaseTTL})
	defer le.Stop()
	le.Promote(0)

	pastWindow := monoWindowEndUnix - time.Now().Unix() + 24*3600 // one day past the window
	for i, ttl := range []int64{3600, pastWindow} {
		if ttl > MaxLeaseTTL {
			t.Fatalf("ttl %d above MaxLeaseTTL", ttl)
		}
		l, err := le.Grant(LeaseID(i+1), ttl)
		if errors.Is(err, ErrLeaseTTLTooLarge) {
			continue // refused: no lease, no expiry
		}
		if err != nil {
			t.Fatal(err)
		}
		e := leaseExpiry(l)
		t.Logf("ttl %d s (%.1f years): expiry %v", ttl, float64(ttl)/(365.25*86400), e)
		if !hasMono(e) {
			t.Errorf("lease %d (ttl %d s) was granted with an expiry without a monotonic reading: %v", l.ID, ttl, e)
		}
	}
}

// TestLeaseRemainingIgnoresWallStep: a forward step of the wall clock does not
// shorten a lease's remaining time. Remaining is time.Until(expiry) =
// expiry.Sub(time.Now()), expired() is Remaining() <= 0, and expireExists
// tests time.Now().Before(expiry); each falls back to the wall clocks when the
// expiry has no monotonic reading. The test applies the same computations to
// the lessor's own expiries and to a reading taken just after a wall step.
func TestLeaseRemainingIgnoresWallStep(t *testing.T) {
	lg := zap.NewNop()
	dir, be := NewTestBackend(t)
	defer os.RemoveAll(dir)
	defer be.Close()

	le := newLessor(lg, be, clusterLatest(), LessorConfig{MinLeaseTTL: minLeaseTTL})
	defer le.Stop()
	le.Promote(0)

	const step = 30 * 24 * time.Hour // the wall clock stepped 30 days forward
	pastWindow := monoWindowEndUnix - time.Now().Unix() + 24*3600
	for i, ttl := range []int64{3600, pastWindow} {
		l, err := le.Grant(LeaseID(i+1), ttl)
		if errors.Is(err, ErrLeaseTTLTooLarge) {
			continue
		}
		if err != nil {
			t.Fatal(err)
		}
		e := leaseExpiry(l)
		now := time.Now()
		stepped := wallStepped(t, now, step)
		before, after := e.Sub(now), e.Sub(stepped)
		t.Logf("ttl %d s: remaining %v, after a %v wall step %v (lost %v)", ttl, before, step, after, before-after)
		if after != before {
			t.Errorf("lease %d (ttl %d s): a %v wall-clock step shortened its remaining time from %v to %v: "+
				"it is revoked %v before its TTL elapses", l.ID, ttl, step, before, after, before-after)
		}
	}
}
