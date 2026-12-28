// Package toy2 is global-readers' self-test of an address kept in a variable: every load through such a pointer counts.
package toy2

import "time"

var V = 5 * time.Second

var ptr = &V

func deref(p *time.Duration) time.Duration { return *p }

func ReadPointer() time.Duration { return deref(ptr) }

func CleanLocal() time.Duration { d := time.Second; return d }
