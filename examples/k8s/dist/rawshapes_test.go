package dist

// K10-7: which Raw shapes the store's wire (storecodec.go) carries, for Upamanyu's T1 question
// (#50, 2026-11-29): does any shape the store returns fail to round-trip? (K10-8: RawOK, the API
// server's flag for a Raw that did not, is gone; this stays as the codec's regression test.) A shape "round-trips" when the Raw decoded from EncStoreOut's bytes is
// reflect.DeepEqual to the store's (what Kubernetes' checker compares: correctness/model.go and
// watch.go compare responses, errors and event objects with reflect.DeepEqual).
//
//   - TestRawShapesReal drives the real store (one fresh member, the driver's Gen traffic of every
//     kind through k8s.Serve, as TestCompactedProvenance does) in two modes, "plain" and "compact"
//     (a client compacting every millisecond: ResourceExpired errors and watch Error events), then
//     calls the store once per kind over a closed client (the client's own errors). It logs every
//     shape seen with its counts (lines "risk: shape ...") and fails if a shape that FailureFree
//     lets through to Kubernetes' checker (a unary answer other than EOther, a watch that did not
//     fail) does not round-trip.
//   - TestRawShapesConstructed builds the shapes the traffic does not reach (every StorageError
//     constructor, InternalError, InvalidError, the client's raw errors, StatusErrors of the
//     watcher and of a paged List's compaction, foreign and typed-nil objects) and pins, for each,
//     whether it round-trips, and checks that one that does not is an error decoded as
//     errOtherWire's (whose driver output is EOther).
//
// Run: go test -run 'TestRawShapes' -v ./ (from examples/k8s/dist; TestRawShapesReal takes about a
// minute per mode).

import (
	"context"
	"errors"
	"fmt"
	"net/http"
	"reflect"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"

	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime/schema"
	"k8s.io/apimachinery/pkg/util/validation/field"
	"k8s.io/apimachinery/pkg/watch"
	"k8s.io/apiserver/pkg/storage"

	"github.com/mit-pdos/etcd-grove/examples/lib/lintest"

	k8s "github.com/mit-pdos/etcd-grove/examples/k8s/etcd3"
)

var riskRS = riskMember{"k8srisk-rs", 24821, 24822}

// rawShape names r's shape: its object's type (a list's items nil, empty or not, its remaining
// count nil or not), its error's type (a StorageError's code and inner error's type, a
// StatusError's reason, code and causes), its events' types and objects' types (each distinct
// pair once, in order of appearance).
func rawShape(r k8s.Raw) string {
	var parts []string
	if r.Object != nil {
		parts = append(parts, "obj="+objShape(r.Object))
	}
	if r.Err != nil {
		parts = append(parts, "err="+errShape(r.Err))
	}
	if r.Events != nil {
		seen := map[string]bool{}
		var evs []string
		for _, ev := range r.Events {
			s := string(ev.Type) + ":" + objShape(ev.Object)
			if !seen[s] {
				seen[s] = true
				evs = append(evs, s)
			}
		}
		parts = append(parts, "events=["+strings.Join(evs, ",")+"]")
	}
	if len(parts) == 0 {
		return "empty"
	}
	return strings.Join(parts, " ")
}

func objShape(o any) string {
	switch v := o.(type) {
	case *k8s.ObjList:
		if v == nil {
			return "*ObjList(nil)"
		}
		items := "nil"
		if v.Items != nil {
			items = "empty"
			if len(v.Items) > 0 {
				items = "n"
			}
		}
		rem := "nil"
		if v.RemainingItemCount != nil {
			rem = "set"
		}
		return fmt.Sprintf("*ObjList(items %s, rem %s, cont %v)", items, rem, v.Continue != "")
	case *metav1.Status:
		if v == nil {
			return "*Status(nil)"
		}
		return "*Status(" + statusShape(*v) + ")"
	}
	return fmt.Sprintf("%T", o)
}

func statusShape(st metav1.Status) string {
	causes := "nodetails"
	if st.Details != nil {
		var cs []string
		for _, c := range st.Details.Causes {
			cs = append(cs, string(c.Type))
		}
		causes = "causes[" + strings.Join(cs, ",") + "]"
	}
	return fmt.Sprintf("%s %d %s", st.Reason, st.Code, causes)
}

func errShape(err error) string {
	switch v := err.(type) {
	case *storage.StorageError:
		if v == nil {
			return "*StorageError(nil)"
		}
		return fmt.Sprintf("*StorageError(code %d, inner %T)", v.Code, v.Unwrap())
	case *apierrors.StatusError:
		if v == nil {
			return "*StatusError(nil)"
		}
		return "*StatusError(" + statusShape(v.ErrStatus) + ")"
	}
	del, upd := k8s.Rejections()
	if err == del {
		return "errDeleteRejected"
	}
	if err == upd {
		return "errUpdateRejected"
	}
	return fmt.Sprintf("%T(%q)", err, trunc(err.Error()))
}

func trunc(s string) string {
	if len(s) > 60 {
		return s[:60] + "..."
	}
	return s
}

// roundTrip sends out through the store's wire as an API server does: whether the decoded Raw is
// reflect.DeepEqual to out.Raw. A panic in EncStoreOut is reported as such (panicked).
func roundTrip(out k8s.Output) (same, panicked bool, back k8s.Raw) {
	defer func() {
		if recover() != nil {
			same, panicked = false, true
		}
	}()
	so, ok := DecOutput(EncStoreOut(out))
	if !ok {
		return false, false, k8s.Raw{}
	}
	return reflect.DeepEqual(so.Out.Raw, out.Raw), false, so.Out.Raw
}

// shapeStat is one shape's counts in a run: answers, how many FailureFree counts as failed (a
// unary EOther, a failed watch), how many did not round-trip.
type shapeStat struct {
	n, failed, notSame int
	example            string
}

type shapeTable struct {
	mu sync.Mutex
	m  map[string]*shapeStat
}

func (tb *shapeTable) add(in k8s.Input, out k8s.Output) {
	failed := (in.Kind == k8s.KWatch && out.WFailed && !in.Skip) || (in.Kind != k8s.KWatch && out.Err == k8s.EOther)
	same, panicked, _ := roundTrip(out)
	sh := kname(in.Kind) + " " + rawShape(out.Raw)
	if panicked {
		sh += " (EncStoreOut panicked)"
	}
	tb.mu.Lock()
	defer tb.mu.Unlock()
	st := tb.m[sh]
	if st == nil {
		st = &shapeStat{}
		tb.m[sh] = st
		if out.Raw.Err != nil {
			st.example = trunc(out.Raw.Err.Error())
		}
	}
	st.n++
	if failed {
		st.failed++
	}
	if !same {
		st.notSame++
	}
}

// report logs the table and fails on a shape that reaches Kubernetes' checker without crossing
// the wire unchanged.
func (tb *shapeTable) report(t *testing.T, mode string) {
	tb.mu.Lock()
	defer tb.mu.Unlock()
	var ks []string
	for k := range tb.m {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	for _, k := range ks {
		st := tb.m[k]
		t.Logf("risk: shape [%s] %s: n=%d failed=%d notRoundTrip=%d %s", mode, k, st.n,
			st.failed, st.notSame, st.example)
		if st.n > st.failed && st.notSame > 0 {
			t.Errorf("risk: shape [%s] %s reaches the checker but does not cross the wire unchanged", mode, k)
		}
	}
}

// TestRawShapesReal: the store's real answers.
func TestRawShapesReal(t *testing.T) {
	for _, mode := range []string{"plain", "compact"} {
		t.Run(mode, func(t *testing.T) {
			riskChild(t, "TestRawShapesReal/"+mode, mode, []riskMember{riskRS}, func(t *testing.T, mode string) {
				rawShapesRun(t, mode)
			})
		})
	}
}

func rawShapesRun(t *testing.T, mode string) {
	kc, cli := startRisk(t, riskRS)
	seeded, s := newRiskStore(t, kc, cli)
	tb := &shapeTable{m: map[string]*shapeStat{}}
	const clients, ops, watchers, wops = 4, 400, 2, 40
	tbl := seeded.NewCache(clients, ops)
	stop := make(chan struct{})
	done := make(chan struct{})
	go func() {
		defer close(done)
		for mode == "compact" {
			select {
			case <-stop:
				return
			default:
			}
			if r, ok := curRev(cli); ok {
				cli.Compact(context.Background(), r)
			}
			time.Sleep(time.Millisecond)
		}
	}()
	var mu sync.Mutex
	var sample []k8s.Input
	apply := func(input any) any {
		in := input.(k8s.Input)
		out := k8s.Serve(s, in)
		tb.add(in, out)
		mu.Lock()
		if len(sample) < 64 && !in.Skip {
			sample = append(sample, in)
		}
		mu.Unlock()
		k8s.Record(tbl, in, out)
		return out
	}
	gen := func(id int) any { return k8s.Gen(tbl, id) }
	lintest.RunLin2(k8s.AcceptAll(), apply, gen, lintest.CounterClock(), clients, ops, watchers, wops,
		CheckTimeout)
	// the watches again, concurrent with writers (in the traffic above most watches come after the
	// unary operations, and are skipped): a fresh cache whose unary count is never reached, 4
	// writers and 8 watchers of 25 watches each
	tw := seeded.NewCache(4, 1<<40)
	wstop := make(chan struct{})
	var wg, wwg sync.WaitGroup
	for c := 0; c < 4; c++ {
		wg.Add(1)
		go func(c int) {
			defer wg.Done()
			for {
				select {
				case <-wstop:
					return
				default:
				}
				in := k8s.Gen(tw, c)
				out := k8s.Serve(s, in)
				tb.add(in, out)
				k8s.Record(tw, in, out)
			}
		}(c)
	}
	for w := 0; w < 8; w++ {
		wwg.Add(1)
		go func(id int) {
			defer wwg.Done()
			for i := 0; i < 25; i++ {
				in := k8s.Gen(tw, id)
				out := k8s.Serve(s, in)
				tb.add(in, out)
				k8s.Record(tw, in, out)
			}
		}(4 + w)
	}
	wwg.Wait()
	close(wstop)
	wg.Wait()
	close(stop)
	<-done
	// the client's own errors: every sampled input again, over the closed client
	kc.Close()
	for _, in := range sample {
		tb.add(in, k8s.Serve(s, in))
	}
	tb.report(t, mode)
}

// constructed is a Raw the traffic does not reach, with where the store makes it.
type constructed struct {
	name  string
	where string
	raw   k8s.Raw
	// the pinned verdict: the decoded Raw is DeepEqual to it; EncStoreOut panics
	same, panics bool
}

// TestRawShapesConstructed: the shapes the traffic does not reach, each with its verdict pinned.
func TestRawShapesConstructed(t *testing.T) {
	key := "/registry/objs/a"
	o := k8s.Obj{Namespace: "a", Name: "b", ResourceVersion: 4}
	var nilObj *k8s.Obj
	var nilList *k8s.ObjList
	var nilSE *storage.StorageError
	var nilStE *apierrors.StatusError
	continued := apierrors.NewResourceExpired("The provided continue parameter is too old ...")
	continued.ErrStatus.ListMeta.Continue = "tok"
	internalEv := apierrors.NewInternalError(fmt.Errorf("unable to decode an event: %w", errors.New("bad"))).Status()
	expiredEv := apierrors.NewResourceExpired("The resourceVersion for the provided watch is too old.").Status()
	cs := []constructed{
		// StorageError, every constructor (errors.go)
		{"StorageError KeyNotFound", "Get/Delete/GuaranteedUpdate", k8s.Raw{Err: storage.NewKeyNotFoundError(key, 5)}, true, false},
		{"StorageError KeyExists", "Create", k8s.Raw{Err: storage.NewKeyExistsError(key, 0)}, true, false},
		{"StorageError ResourceVersionConflicts", "not in etcd3/store.go", k8s.Raw{Err: storage.NewResourceVersionConflictsError(key, 3)}, true, false},
		{"StorageError Unreachable", "not in etcd3/store.go", k8s.Raw{Err: storage.NewUnreachableError(key, 3)}, true, false},
		{"StorageError InvalidObj (precondition)", "Preconditions.Check", k8s.Raw{Err: storage.NewInvalidObjError(key, "Precondition failed: UID in precondition: x, UID in object meta: y")}, true, false},
		{"StorageError Timeout", "store.go:1033 (list, request timeout)", k8s.Raw{Err: storage.NewTimeoutError(key, "request did not complete within requested timeout")}, true, false},
		{"StorageError CorruptObj, errors.New inner", "NewCorruptObjError", k8s.Raw{Err: storage.NewCorruptObjError(key, errors.New("decode failed"))}, false, false},
		{"StorageError CorruptObj, wrapped inner", "NewCorruptObjError(key, decode error)", k8s.Raw{Err: storage.NewCorruptObjError(key, fmt.Errorf("decode: %w", errors.New("bad")))}, false, false},
		{"StorageError with RV and inner", "(none; Code/RV/inner combination)", k8s.Raw{Err: func() error { e := storage.NewTimeoutError(key, "m"); e.ResourceVersion = 9; return e }()}, true, false},
		{"typed-nil *StorageError", "never returned (carried exactly since K10-8; encErr panicked on it)", k8s.Raw{Err: nilSE}, true, false},
		// the other storage errors
		{"storage.InternalError (value, unexported inner)", "store.go:320,373,592,1209 (transform/decode failure)", k8s.Raw{Err: storage.NewInternalError(errors.New("unable to transform"))}, false, false},
		{"storage.InvalidError", "not in etcd3/store.go", k8s.Raw{Err: storage.NewInvalidError(field.ErrorList{field.Invalid(field.NewPath("x"), "v", "bad")})}, false, false},
		{"storage.ErrResourceVersionSetOnCreate", "Create of an object with a resource version (the driver's has none)", k8s.Raw{Err: storage.ErrResourceVersionSetOnCreate}, false, false},
		// StatusErrors
		{"StatusError TooLargeResourceVersion", "Get/GetList with a future MinRV", k8s.Raw{Err: storage.NewTooLargeResourceVersionError(10, 5, 1)}, true, false},
		{"StatusError ResourceExpired", "GetList, compacted (interpretListError)", k8s.Raw{Err: apierrors.NewResourceExpired("The resourceVersion for the provided list is too old.")}, true, false},
		{"StatusError ResourceExpired with Continue", "paged GetList, compacted (handleCompactedErrorForPaging)", k8s.Raw{Err: continued}, true, false},
		{"StatusError StoreReadError", "interpretWatchError (corrupt object deleted)", k8s.Raw{Err: &apierrors.StatusError{ErrStatus: metav1.Status{Status: metav1.StatusFailure, Code: http.StatusInternalServerError, Reason: metav1.StatusReasonStoreReadError, Message: "m"}}}, true, false},
		{"typed-nil *StatusError", "never returned (carried exactly since K10-8; compacted() panicked on it)", k8s.Raw{Err: nilStE}, true, false},
		// the client's raw errors (store.go's `return err`), and the store's own fmt/errors.New
		{"context.Canceled", "client call cancelled", k8s.Raw{Err: context.Canceled}, false, false},
		{"context.DeadlineExceeded", "client call timed out", k8s.Raw{Err: context.DeadlineExceeded}, false, false},
		{"rpctypes.ErrTimeout", "etcd server timeout", k8s.Raw{Err: rpctypes.ErrTimeout}, false, false},
		{"rpctypes.ErrCompacted (raw)", "a Get's range at a compacted revision", k8s.Raw{Err: rpctypes.ErrCompacted}, false, false},
		{"grpc status Unavailable", "transport down", k8s.Raw{Err: status.Error(codes.Unavailable, "connection refused")}, false, false},
		{"fmt.Errorf", "store.go (PrepareObjectForStorage, conversions)", k8s.Raw{Err: fmt.Errorf("PrepareObjectForStorage failed: %v", errors.New("x"))}, false, false},
		// objects
		{"typed-nil *Obj", "never returned", k8s.Raw{Object: nilObj}, true, false},
		{"typed-nil *ObjList", "never returned", k8s.Raw{Object: nilList}, true, false},
		{"foreign object", "never returned (the store fills the caller's *Obj/*ObjList)", k8s.Raw{Object: &metav1.List{}}, false, false},
		// watch events
		{"Error event, InternalError status", "transformErrorToEvent of a non-API error", k8s.Raw{Events: []watch.Event{{Type: watch.Added, Object: &o}, {Type: watch.Error, Object: &internalEv}}}, true, false},
		{"Error event, ResourceExpired status", "transformErrorToEvent of ErrCompacted", k8s.Raw{Events: []watch.Event{{Type: watch.Error, Object: &expiredEv}}}, true, false},
		{"Bookmark, annotated", "initial-events-end bookmark", k8s.Raw{Events: []watch.Event{{Type: watch.Bookmark, Object: &k8s.Obj{ResourceVersion: 9, Annotated: true}}}}, true, false},
		{"event of a foreign object", "timedWatchEvent (only with ListOptions.RecordTimestamps, which the driver never sets)", k8s.Raw{Events: []watch.Event{{Type: watch.Added, Object: &metav1.List{}}}}, false, false},
		{"event with nil object", "never sent", k8s.Raw{Events: []watch.Event{{Type: watch.Error, Object: nil}}}, true, false},
		{"Error event, typed-nil *Status", "never sent (carried exactly since K10-8; compacted() panicked on it)", k8s.Raw{Events: []watch.Event{{Type: watch.Error, Object: (*metav1.Status)(nil)}}}, true, false},
		{"StatusError Invalid", "apierrors.NewInvalid (not the store's)", k8s.Raw{Err: apierrors.NewInvalid(schema.GroupKind{Kind: "K"}, "n", nil)}, true, false},
	}
	for _, c := range cs {
		same, panicked, back := roundTrip(k8s.Output{Raw: c.raw})
		t.Logf("risk: constructed %-45s same=%v panics=%v  [%s] decoded %s", c.name, same, panicked,
			c.where, rawShape(back))
		if same != c.same || panicked != c.panics {
			t.Errorf("%s: same=%v panics=%v, pinned same=%v panics=%v", c.name, same, panicked, c.same, c.panics)
		}
		// one not carried is another error (decoded as errOtherWire's, the driver's EOther) or a
		// foreign object (decoded as nil)
		if !same && !panicked {
			if c.raw.Err != nil && (!reflect.DeepEqual(back.Err, errOtherWire()) || !driverEOther(c.raw.Err)) {
				t.Errorf("%s: not carried, but decoded as %v (driver's EOther: %v)", c.name, back.Err, driverEOther(c.raw.Err))
			}
		}
	}
}

// driverEOther says whether the driver's output of the store's error err is EOther (etcd3's errOut:
// a StorageError KeyNotFound, KeyExists or InvalidObj, a too-large resource version and a
// callback's rejection are not).
func driverEOther(err error) bool {
	if se, ok := err.(*storage.StorageError); ok && se != nil {
		switch se.Code {
		case storage.ErrCodeKeyNotFound, storage.ErrCodeKeyExists, storage.ErrCodeInvalidObj:
			return false
		}
	}
	del, upd := k8s.Rejections()
	return !storage.IsTooLargeResourceVersion(err) && err != del && err != upd
}
