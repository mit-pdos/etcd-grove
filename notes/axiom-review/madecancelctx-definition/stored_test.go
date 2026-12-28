// Evidence for ../madecancelctx-definition.md. Run: GOTOOLCHAIN=go1.27.3 go test -v ./...
package madecancelctx

import (
	"context"
	"errors"
	"net/http"
	"net/http/httptest"
	"reflect"
	"sync"
	"testing"
	"time"
	"unsafe"
)

var noLeader = errors.New("etcdserver: no leader")

// cancellable is etcd's cancellableContext (server/etcdserver/api/v3rpc/interceptor.go:270-304), copied.
type cancellable struct {
	context.Context
	lock         sync.RWMutex
	cancel       context.CancelFunc
	cancelReason error
}

func newCancellable(parent context.Context) *cancellable {
	ctx, cancel := context.WithCancel(parent)
	return &cancellable{Context: ctx, cancel: cancel}
}

func (c *cancellable) Cancel(reason error) {
	c.lock.Lock()
	c.cancelReason = reason
	c.lock.Unlock()
	c.cancel()
}

func (c *cancellable) Err() error {
	c.lock.RLock()
	defer c.lock.RUnlock()
	if c.cancelReason != nil {
		return c.cancelReason
	}
	return c.Context.Err()
}

// storedCause reads the cause field of the *cancelCtx that a *cancelCtx or *timerCtx is or embeds.
func storedCause(c context.Context) error {
	v := reflect.ValueOf(c).Elem()
	if f := v.FieldByName("cancelCtx"); f.IsValid() {
		v = f
	}
	f := v.FieldByName("cause")
	return *(*error)(unsafe.Pointer(f.UnsafeAddr()))
}

// A context over etcd's wrapper stores ErrGRPCNoLeader as its error (made once the wrapper is done), never
// as its cause; Cause returns it only between Cancel's store of the reason and the embedded cancel.
func TestNoLeaderStored(t *testing.T) {
	check := func(name string, c context.Context, err, cause error) {
		t.Helper()
		<-c.Done()
		if c.Err() != err || storedCause(c) != cause || context.Cause(c) != cause {
			t.Errorf("%s: Err=%v stored cause=%v Cause=%v, expected %v, %v", name, c.Err(), storedCause(c), context.Cause(c), err, cause)
		}
	}
	w := newCancellable(context.Background())
	live, c1 := context.WithTimeout(w, time.Hour)
	defer c1()
	w.Cancel(noLeader)
	done, c2 := context.WithTimeout(w, time.Hour)
	defer c2()
	doneC, c3 := context.WithCancel(w)
	defer c3()
	grand, c4 := context.WithTimeout(done, time.Hour)
	defer c4()
	check("child made before", live, context.Canceled, context.Canceled)
	check("WithTimeout child made after", done, noLeader, context.Canceled)
	check("WithCancel child made after", doneC, noLeader, context.Canceled)
	check("grandchild", grand, noLeader, context.Canceled)

	w2 := newCancellable(context.Background())
	w2.cancelReason = noLeader // Cancel, before its c.cancel()
	if got := context.Cause(w2); got != noLeader {
		t.Errorf("Cause in the window: %v", got)
	}
}

var bad = errors.New("lease not found")

// over has the Err of its own; under it, a *cancelCtx whose stored error is bad and whose cause is Canceled.
type over struct{ context.Context }

func (c over) Err() error {
	if c.Context.Err() == nil {
		return nil
	}
	return context.Canceled
}

// root has its own Done channel, so propagateCancel(root, ·) takes its goroutine arm.
type root struct {
	context.Context
	done chan struct{}
}

func (r root) Done() <-chan struct{} { return r.done }
func (r root) Err() error {
	select {
	case <-r.done:
		return bad
	default:
		return nil
	}
}

func mk() (context.Context, func()) {
	q, cancel := context.WithCancel(context.Background())
	cancel()
	r := root{q, make(chan struct{})}
	p, _ := context.WithCancel(r)
	return over{p}, func() { close(r.done) }
}

// The hidden errors E of the found *cancelCtx reach a context's child, but not the error of http.Client.Do.
func TestFoundErrNotReturned(t *testing.T) {
	ctx, fire := mk()
	child, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	fire()
	<-child.Done()
	if child.Err() != bad || ctx.Err() != context.Canceled || context.Cause(ctx) != context.Canceled {
		t.Fatalf("child.Err=%v ctx.Err=%v Cause=%v", child.Err(), ctx.Err(), context.Cause(ctx))
	}
	for _, h2 := range []bool{false, true} {
		block, got := make(chan struct{}), make(chan string, 1)
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(_ http.ResponseWriter, r *http.Request) { got <- r.Proto; <-block }))
		s.EnableHTTP2 = h2
		s.StartTLS()
		ctx, fire := mk()
		req, _ := http.NewRequestWithContext(ctx, "GET", s.URL, nil)
		var proto string
		fired := make(chan struct{})
		go func() { proto = <-got; fire(); close(fired) }()
		_, err := s.Client().Do(req)
		<-fired
		if (proto == "HTTP/2.0") != h2 {
			t.Errorf("proto %s, h2=%v", proto, h2)
		}
		if errors.Is(err, bad) || !errors.Is(err, context.Canceled) {
			t.Errorf("%s: %v", proto, err)
		}
		close(block)
		s.Close()
	}
}
