package wgtest

import (
	"sync"
	"testing"
)

func add(n int64) (p any) {
	defer func() { p = recover() }()
	var wg sync.WaitGroup
	wg.Add(int(n))
	return nil
}

func TestBound(t *testing.T) {
	t.Logf("Add(2^31-1): panic=%v", add(1<<31-1))
	t.Logf("Add(2^31):   panic=%v", add(1<<31))
	// stepwise: counter at 2^31-1 then Add(1)
	var wg sync.WaitGroup
	wg.Add(1<<31 - 1)
	func() {
		defer func() { t.Logf("counter 2^31-1, Add(1): panic=%v", recover()) }()
		wg.Add(1)
	}()
}
