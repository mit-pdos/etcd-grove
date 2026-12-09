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
	"strings"
	"testing"
	"time"
	"unsafe"
)

// timeRep is time.Time's representation (go1.27.3 time.go): wall holds
// hasMonotonic | 33-bit seconds since 1885 | 30-bit nanoseconds when the
// monotonic reading is present, ext the monotonic reading then.
type timeRep struct {
	wall uint64
	ext  int64
	loc  *time.Location
}

// reading returns the time.Time that time.Now would return at a monotonic
// reading of ext nanoseconds (since the process started) with the wall clock
// at unix seconds. Go builds such a value only after decades of uptime, so it
// is set in the representation.
func reading(t *testing.T, unix int64, ext int64) time.Time {
	const hasMonotonic = 1 << 63
	const nsecShift = 30
	const unixTo1885 = 2682288000 // seconds from 1885-01-01 to 1970-01-01
	sec := uint64(unix + unixTo1885)
	if sec>>33 != 0 {
		t.Fatalf("wall clock outside the monotonic window")
	}
	var r time.Time
	p := (*timeRep)(unsafe.Pointer(&r))
	p.wall = hasMonotonic | sec<<nsecShift
	p.ext = ext
	return r
}

func monoOf(x time.Time) (int64, bool) {
	p := (*timeRep)(unsafe.Pointer(&x))
	return p.ext, p.wall&(1<<63) != 0
}

// TestPileRefreshKeepsMonotonicReading checks the mechanics of the schedule in
// nonissues/etcd-lease-promote-pile-nomono-renew.md (not the schedule itself:
// it calls no Promote or Renew). Promote's pile-up refresh of the
// 2757969026892nd lease of one window (target 750, extension 1 s, TTL
// MaxLeaseTTL), at a reading with 145.8 years of monotonic time and the wall
// clock at 1975-01-01, gives an expiry without a monotonic reading whose wall
// clock (2121) is inside Go's window. A Renew's new expiry, from a reading one
// second later with the wall clock stepped to 2100, is After it (the wall
// clocks are compared) and replaces it, though it is 116.5 years earlier on the
// monotonic clock; a reading with the wall clock at 2122 finds it expired.
func TestPileRefreshKeepsMonotonicReading(t *testing.T) {
	const m0 = 4600000000000000000 // the refresh's reading, below 2^62
	const k = 2757969026892         // the lease's place in its window
	ttl := int64(MaxLeaseTTL)
	delay := promoteDelay(k, 750, 0)
	d := addDurationSat(addDurationSat(delay, time.Second), ttlDuration(ttl))
	r0 := reading(t, 157766400, m0) // 1975-01-01T00:00:00Z
	e := r0.Add(d)                  // Lease.refresh's time.Now().Add(...)
	t.Logf("delay %v (%.2f years), the refresh adds %v", delay, delay.Hours()/24/365.25, d)
	t.Logf("piled expiry %s", e.String())
	if strings.Contains(e.String(), " m=") {
		t.Logf("the piled expiry keeps its monotonic reading")
		return
	}
	r1 := reading(t, 4102444800, m0+int64(time.Second)) // 2100-01-01T00:00:00Z, one second later
	n := r1.Add(ttlDuration(ttl))                       // refreshKeepLater's newExpiry
	nm, nok := monoOf(n)
	t.Logf("Renew's expiry %s, After the piled one: %v; the piled one not yet expired: %v",
		n.String(), n.After(e), r1.Before(e))
	if nok && n.After(e) && r1.Before(e) {
		// the piled expiry's exact monotonic value is m0 + d, past int64
		short := float64(m0) + float64(d) - float64(nm)
		t.Errorf("the piled expiry has no monotonic reading (wall clock in %d): a Renew with the wall "+
			"clock stepped to 2100 replaces it by one %.2f years earlier on the monotonic clock",
			e.Year(), short/float64(time.Hour)/24/365.25)
	}
	r2 := reading(t, 4796668800, m0+int64(time.Second)) // 2122-01-01T00:00:00Z
	if !r2.Before(e) {
		t.Errorf("a reading one second after the refresh, with the wall clock stepped to 2122, finds " +
			"the piled lease expired (expireExists' now.Before(item.time) is false)")
	}
}
