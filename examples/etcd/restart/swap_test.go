package restart

import (
	"net/http"
	"net/http/httptest"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// blockingHandler counts its calls; each call signals entered and blocks until release is closed.
type blockingHandler struct {
	calls   atomic.Int64
	entered chan struct{}
	release chan struct{}
}

func (h *blockingHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	h.calls.Add(1)
	h.entered <- struct{}{}
	<-h.release
	w.WriteHeader(http.StatusNoContent)
}

// countingHandler counts its calls and answers 204.
type countingHandler struct{ calls atomic.Int64 }

func (h *countingHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	h.calls.Add(1)
	w.WriteHeader(http.StatusNoContent)
}

func serve(sw *raftSwap) int {
	rec := httptest.NewRecorder()
	sw.ServeHTTP(rec, httptest.NewRequest("POST", "/raft/snapshot", nil))
	return rec.Code
}

// TestSwapDrain checks that the stopped incarnation's handler cannot run past the swap's close
// (restartMember's, before the new incarnation is built): close waits for a call of the old handler
// still running, a request after close is answered 503 without reaching any handler, and after set
// requests reach the new handler only.
func TestSwapDrain(t *testing.T) {
	old := &blockingHandler{entered: make(chan struct{}), release: make(chan struct{})}
	sw := &raftSwap{mu: new(sync.Mutex), h: old}

	// a call of the old handler, running
	served := make(chan int)
	go func() { served <- serve(sw) }()
	<-old.entered

	// close waits for it
	closed := make(chan struct{})
	go func() { sw.close(); close(closed) }()
	for {
		sw.mu.Lock()
		isClosed := sw.h == nil
		sw.mu.Unlock()
		if isClosed {
			break
		}
		time.Sleep(time.Millisecond)
	}
	// while closing: refused, the old handler not called
	if c := serve(sw); c != http.StatusServiceUnavailable {
		t.Fatalf("request while closing: status %d, want 503", c)
	}
	select {
	case <-closed:
		t.Fatal("close returned while a call of the old handler was running")
	case <-time.After(50 * time.Millisecond):
	}
	close(old.release)
	if c := <-served; c != http.StatusNoContent {
		t.Fatalf("the old handler's call: status %d, want 204", c)
	}
	select {
	case <-closed:
	case <-time.After(5 * time.Second):
		t.Fatal("close did not return once the old handler's call ended")
	}

	// after close: refused, the old handler not called
	if c := serve(sw); c != http.StatusServiceUnavailable {
		t.Fatalf("request after close: status %d, want 503", c)
	}
	if n := old.calls.Load(); n != 1 {
		t.Fatalf("old handler called %d times, want 1", n)
	}

	// after set: the new handler, never the old one
	nw := &countingHandler{}
	sw.set(nw)
	if c := serve(sw); c != http.StatusNoContent {
		t.Fatalf("request after set: status %d, want 204", c)
	}
	if n, o := nw.calls.Load(), old.calls.Load(); n != 1 || o != 1 {
		t.Fatalf("after set: new handler called %d times (want 1), old %d (want 1)", n, o)
	}
	sw.mu.Lock()
	busy := sw.busy
	sw.mu.Unlock()
	if busy != 0 {
		t.Fatalf("busy %d after every call returned, want 0", busy)
	}
}
