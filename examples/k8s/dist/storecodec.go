package dist

// The store workload's wire: the driver's Input and Output (examples/k8s/etcd3, through its
// export.go) as bytes, every field in order through examples/etcd/dist/enc, and the Output's Raw
// (what the store returned, which only the maintainers' checker reads) in an encoding of the
// values the store returns: an *Obj or *ObjList, a *storage.StorageError, the callbacks' own
// errors, a *apierrors.StatusError (its Status), and watch events of those objects or of a
// *metav1.Status, typed-nil pointers of those types included. Kubernetes' checker compares
// responses with reflect.DeepEqual, so every value the store answers with outside a failed call
// decodes to one DeepEqual to it (TestRawShapes* pin this). The errors the encoding does not carry
// (the client's own, a storage.InternalError, a corrupt object's error with its inner error, any
// other) are sent as "another error" (rawOther), which decodes to errOtherWire: the driver's
// output of each is EOther (errOut), a failed call, on which Kubernetes' checker never runs
// (FailureFree). So does an object of another type (never returned). The API server also says
// whether the store answered etcd's "compacted" (Compacted), read off the store's own answer.
// (Until K10-8, 2026-11-29: the API server re-decoded its encoding, flagged a Raw that did not
// survive it (RawOK), and the orchestrator then skipped Kubernetes' checker.)

import (
	"errors"

	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/apimachinery/pkg/watch"
	"k8s.io/apiserver/pkg/storage"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/enc"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"

	k8s "github.com/mit-pdos/etcd-grove/examples/k8s/etcd3"
)

// StoreOut is an API server's answer: the driver's output, and whether the store's answer was
// etcd's "compacted" (Compacted, which the API server reads off the store's own answer).
type StoreOut struct {
	Out       k8s.Output
	Compacted bool
}

// compacted says whether the store's answer raw is etcd's "compacted", as Kubernetes' etcd3
// storage reports it (errors.go, interpretListError and interpretWatchError: ResourceExpired, 410
// Gone with reason Expired): a List's error, or a watch's Error event. A typed-nil *StatusError,
// *StorageError or *metav1.Status is not (apierrors.IsResourceExpired would dereference the
// errors).
func compacted(raw k8s.Raw) bool {
	switch v := raw.Err.(type) {
	case *apierrors.StatusError:
		if v == nil {
			return false
		}
	case *storage.StorageError:
		if v == nil {
			return false
		}
	}
	if raw.Err != nil && apierrors.IsResourceExpired(raw.Err) {
		return true
	}
	for _, ev := range raw.Events {
		if ev.Type != watch.Error {
			continue
		}
		if st, ok := ev.Object.(*metav1.Status); ok && st != nil && st.Reason == metav1.StatusReasonExpired {
			return true
		}
	}
	return false
}

func encObj(e *enc.Enc, o k8s.Obj) {
	e.Str(o.Namespace)
	e.Str(o.Name)
	e.Str(o.UID)
	e.Str(o.Value)
	e.Str(o.Node)
	e.Str(o.App)
	e.U64(o.ResourceVersion)
	e.Bool(o.Annotated)
}

func decObj(d *enc.Dec) k8s.Obj {
	return k8s.Obj{Namespace: d.Str(), Name: d.Str(), UID: d.Str(), Value: d.Str(), Node: d.Str(),
		App: d.Str(), ResourceVersion: d.U64(), Annotated: d.Bool()}
}

// EncInput is in's encoding.
func EncInput(in k8s.Input) []byte {
	e := &enc.Enc{}
	e.Int(in.Kind)
	e.Str(in.Key)
	e.Str(in.Val)
	e.Str(in.Node)
	e.Str(in.App)
	e.Bool(in.HasReject)
	e.Str(in.Reject)
	e.Bool(in.NoOp)
	e.Bool(in.IgnoreNotFound)
	e.Str(in.UID)
	e.Bool(in.HasPreUID)
	e.Str(in.PreUID)
	e.Bool(in.HasPreRV)
	e.Str(in.PreRV)
	e.Bool(in.UseCached)
	encObj(e, in.Cached)
	e.Str(in.MinRV)
	e.Str(in.ListKey)
	e.Bool(in.Recursive)
	e.Int(in.Match)
	e.Int(in.Field)
	e.Str(in.SelNS)
	e.Str(in.SelName)
	e.Str(in.SelNode)
	e.Str(in.SelApp)
	e.I64(in.Limit)
	e.Int(in.Client)
	e.Str(in.WKey)
	e.Int(in.SendInit)
	e.Bool(in.Bookmarks)
	e.Int(in.Behavior)
	e.Bool(in.Skip)
	return e.B
}

// DecInput inverts EncInput, or false.
func DecInput(b []byte) (k8s.Input, bool) {
	d := enc.NewDec(b)
	var in k8s.Input
	in.Kind = d.Int()
	in.Key = d.Str()
	in.Val = d.Str()
	in.Node = d.Str()
	in.App = d.Str()
	in.HasReject = d.Bool()
	in.Reject = d.Str()
	in.NoOp = d.Bool()
	in.IgnoreNotFound = d.Bool()
	in.UID = d.Str()
	in.HasPreUID = d.Bool()
	in.PreUID = d.Str()
	in.HasPreRV = d.Bool()
	in.PreRV = d.Str()
	in.UseCached = d.Bool()
	in.Cached = decObj(d)
	in.MinRV = d.Str()
	in.ListKey = d.Str()
	in.Recursive = d.Bool()
	in.Match = d.Int()
	in.Field = d.Int()
	in.SelNS = d.Str()
	in.SelName = d.Str()
	in.SelNode = d.Str()
	in.SelApp = d.Str()
	in.Limit = d.I64()
	in.Client = d.Int()
	in.WKey = d.Str()
	in.SendInit = d.Int()
	in.Bookmarks = d.Bool()
	in.Behavior = d.Int()
	in.Skip = d.Bool()
	return in, d.Done()
}

// The tags of a Raw's objects and errors. rawNil*: a typed-nil pointer of that type. rawOther: a
// value the encoding does not carry (decoded as nil, or as errOtherWire).
const (
	rawNone = iota
	rawObj
	rawList
	rawStatus
	rawStorageErr
	rawDeleteRejected
	rawUpdateRejected
	rawStatusErr
	rawOther
	rawNilObj
	rawNilList
	rawNilStatus
	rawNilStorageErr
	rawNilStatusErr
)

// errOtherWire is what an error the encoding does not carry decodes to.
func errOtherWire() error {
	return errors.New("k8sdist: an error the store workload's wire does not carry")
}

// encOptI64 appends an *int64: whether it is not nil, then its value.
func encOptI64(e *enc.Enc, p *int64) {
	e.Bool(p != nil)
	if p != nil {
		e.I64(*p)
	}
}

func decOptI64(d *enc.Dec) *int64 {
	if !d.Bool() {
		return nil
	}
	x := d.I64()
	return &x
}

// encStatus appends a metav1.Status (a watch's Error event's object, a StatusError's status), every
// field in order, nil pointers and slices as such (until 2026-11-27, G5: as JSON).
func encStatus(e *enc.Enc, st metav1.Status) {
	e.Str(st.Kind)
	e.Str(st.APIVersion)
	e.Str(st.SelfLink)
	e.Str(st.ResourceVersion)
	e.Str(st.Continue)
	encOptI64(e, st.RemainingItemCount)
	e.Bool(st.ShardInfo != nil)
	if st.ShardInfo != nil {
		e.Str(st.ShardInfo.Selector)
	}
	e.Str(st.Status)
	e.Str(st.Message)
	e.Str(string(st.Reason))
	e.Bool(st.Details != nil)
	if dt := st.Details; dt != nil {
		e.Str(dt.Name)
		e.Str(dt.Group)
		e.Str(dt.Kind)
		e.Str(string(dt.UID))
		e.Bool(dt.Causes == nil)
		e.Int(len(dt.Causes))
		for _, c := range dt.Causes {
			e.Str(string(c.Type))
			e.Str(c.Message)
			e.Str(c.Field)
		}
		e.I64(int64(dt.RetryAfterSeconds))
	}
	e.I64(int64(st.Code))
}

func decStatus(d *enc.Dec) metav1.Status {
	var st metav1.Status
	st.Kind = d.Str()
	st.APIVersion = d.Str()
	st.SelfLink = d.Str()
	st.ResourceVersion = d.Str()
	st.Continue = d.Str()
	st.RemainingItemCount = decOptI64(d)
	if d.Bool() {
		st.ShardInfo = &metav1.ShardInfo{Selector: d.Str()}
	}
	st.Status = d.Str()
	st.Message = d.Str()
	st.Reason = metav1.StatusReason(d.Str())
	if d.Bool() {
		dt := &metav1.StatusDetails{}
		dt.Name = d.Str()
		dt.Group = d.Str()
		dt.Kind = d.Str()
		dt.UID = types.UID(d.Str())
		isNil := d.Bool()
		n := d.Int()
		if !isNil {
			dt.Causes = []metav1.StatusCause{}
		}
		for i := 0; d.Ok && i < n; i++ {
			var c metav1.StatusCause
			c.Type = metav1.CauseType(d.Str())
			c.Message = d.Str()
			c.Field = d.Str()
			dt.Causes = append(dt.Causes, c)
		}
		dt.RetryAfterSeconds = int32(d.I64())
		st.Details = dt
	}
	st.Code = int32(d.I64())
	return st
}

// encObject appends a returned object (nil, *Obj, *ObjList, *metav1.Status; another as rawOther).
func encObject(e *enc.Enc, o runtime.Object) {
	switch v := o.(type) {
	case nil:
		e.Int(rawNone)
	case *k8s.Obj:
		if v == nil {
			e.Int(rawNilObj)
			return
		}
		e.Int(rawObj)
		encObj(e, *v)
	case *k8s.ObjList:
		if v == nil {
			e.Int(rawNilList)
			return
		}
		e.Int(rawList)
		e.Bool(v.Items == nil)
		e.Int(len(v.Items))
		for _, it := range v.Items {
			encObj(e, it)
		}
		e.U64(v.ResourceVersion)
		e.Str(v.Continue)
		e.Bool(v.RemainingItemCount != nil)
		if v.RemainingItemCount != nil {
			e.I64(*v.RemainingItemCount)
		}
	case *metav1.Status:
		if v == nil {
			e.Int(rawNilStatus)
			return
		}
		e.Int(rawStatus)
		encStatus(e, *v)
	default:
		e.Int(rawOther)
	}
}

func decObject(d *enc.Dec) runtime.Object {
	switch d.Int() {
	case rawNone:
		return nil
	case rawObj:
		o := decObj(d)
		return &o
	case rawList:
		l := &k8s.ObjList{}
		isNil := d.Bool()
		n := d.Int()
		if !isNil {
			l.Items = []k8s.Obj{}
		}
		for i := 0; d.Ok && i < n; i++ {
			l.Items = append(l.Items, decObj(d))
		}
		l.ResourceVersion = d.U64()
		l.Continue = d.Str()
		if d.Bool() {
			r := d.I64()
			l.RemainingItemCount = &r
		}
		return l
	case rawStatus:
		st := decStatus(d)
		return &st
	case rawNilObj:
		return (*k8s.Obj)(nil)
	case rawNilList:
		return (*k8s.ObjList)(nil)
	case rawNilStatus:
		return (*metav1.Status)(nil)
	case rawOther:
		// not carried (never returned)
		return nil
	}
	d.Ok = false
	return nil
}

// encErr appends a returned error: nil, a *StorageError (its inner error as errors.New of its
// message: what every constructor but NewCorruptObjError sets), a *StatusError, a callback's
// rejection; another error, or a corrupt object's error with an inner error, as rawOther (the
// driver's EOther, errOut).
func encErr(e *enc.Enc, err error) {
	del, upd := k8s.Rejections()
	switch v := err.(type) {
	case nil:
		e.Int(rawNone)
		return
	case *storage.StorageError:
		if v == nil {
			e.Int(rawNilStorageErr)
			return
		}
		inner := v.Unwrap()
		if v.Code == storage.ErrCodeCorruptObj && inner != nil {
			e.Int(rawOther)
			return
		}
		e.Int(rawStorageErr)
		e.Int(v.Code)
		e.Str(v.Key)
		e.I64(v.ResourceVersion)
		e.Bool(inner != nil)
		if inner != nil {
			e.Str(inner.Error())
		}
		return
	case *apierrors.StatusError:
		if v == nil {
			e.Int(rawNilStatusErr)
			return
		}
		e.Int(rawStatusErr)
		encStatus(e, v.ErrStatus)
		return
	}
	if err == del {
		e.Int(rawDeleteRejected)
		return
	}
	if err == upd {
		e.Int(rawUpdateRejected)
		return
	}
	e.Int(rawOther)
}

func decErr(d *enc.Dec) error {
	del, upd := k8s.Rejections()
	switch d.Int() {
	case rawNone:
		return nil
	case rawStorageErr:
		code, key, rv := d.Int(), d.Str(), d.I64()
		if d.Bool() {
			// the constructors that set an inner error make it errors.New(msg)
			se := storage.NewInvalidObjError(key, d.Str())
			se.Code, se.ResourceVersion = code, rv
			return se
		}
		return &storage.StorageError{Code: code, Key: key, ResourceVersion: rv}
	case rawStatusErr:
		return &apierrors.StatusError{ErrStatus: decStatus(d)}
	case rawDeleteRejected:
		return del
	case rawUpdateRejected:
		return upd
	case rawNilStorageErr:
		return (*storage.StorageError)(nil)
	case rawNilStatusErr:
		return (*apierrors.StatusError)(nil)
	case rawOther:
		return errOtherWire()
	}
	d.Ok = false
	return nil
}

// encRaw appends r.
func encRaw(e *enc.Enc, r k8s.Raw) {
	encObject(e, r.Object)
	encErr(e, r.Err)
	e.Bool(r.Events == nil)
	e.Int(len(r.Events))
	for _, ev := range r.Events {
		e.Str(string(ev.Type))
		encObject(e, ev.Object)
	}
}

func decRaw(d *enc.Dec) k8s.Raw {
	var r k8s.Raw
	r.Object = decObject(d)
	r.Err = decErr(d)
	isNil := d.Bool()
	n := d.Int()
	if !isNil {
		r.Events = []watch.Event{}
	}
	for i := 0; d.Ok && i < n; i++ {
		t := watch.EventType(d.Str())
		r.Events = append(r.Events, watch.Event{Type: t, Object: decObject(d)})
	}
	return r
}

// encOutput is o's encoding, Raw and Compacted last.
func encOutput(o StoreOut) []byte {
	e := &enc.Enc{}
	out := o.Out
	e.Int(out.Err)
	e.Str(out.ErrKey)
	e.I64(out.ErrRV)
	e.Str(out.ErrMsg)
	e.Str(out.Namespace)
	e.Str(out.Name)
	e.Str(out.UID)
	e.Str(out.Value)
	e.Str(out.Node)
	e.Str(out.App)
	e.U64(out.RV)
	e.Str(out.Items)
	e.U64(out.ListRV)
	e.Str(out.Continue)
	e.Bool(out.HasRemaining)
	e.I64(out.Remaining)
	e.Str(out.WEvents)
	e.Bool(out.WFailed)
	encRaw(e, out.Raw)
	e.Bool(o.Compacted)
	return e.B
}

// DecOutput inverts the encoding, or false.
func DecOutput(b []byte) (StoreOut, bool) {
	d := enc.NewDec(b)
	var out k8s.Output
	out.Err = d.Int()
	out.ErrKey = d.Str()
	out.ErrRV = d.I64()
	out.ErrMsg = d.Str()
	out.Namespace = d.Str()
	out.Name = d.Str()
	out.UID = d.Str()
	out.Value = d.Str()
	out.Node = d.Str()
	out.App = d.Str()
	out.RV = d.U64()
	out.Items = d.Str()
	out.ListRV = d.U64()
	out.Continue = d.Str()
	out.HasRemaining = d.Bool()
	out.Remaining = d.I64()
	out.WEvents = d.Str()
	out.WFailed = d.Bool()
	out.Raw = decRaw(d)
	comp := d.Bool()
	return StoreOut{Out: out, Compacted: comp}, d.Done()
}

// EncStoreOut is out's encoding as an API server sends it, Compacted saying whether out.Raw is
// etcd's "compacted".
func EncStoreOut(out k8s.Output) []byte {
	return encOutput(StoreOut{Out: out, Compacted: compacted(out.Raw)})
}

// StoreCodec is the store workload's remote.Codec: a Get, a List and a watch are reads (they
// write nothing, and may be tried again); an operation without an answer is the driver's output of
// a failed call (EOther: a write's outcome unknown, a read's constraining nothing; a failed watch).
// The orchestrator's outputs are StoreOuts.
func StoreCodec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte { return EncInput(in.(k8s.Input)) },
		DecIn: func(b []byte) (any, bool) {
			in, ok := DecInput(b)
			return in, ok
		},
		EncOut: func(out any) []byte { return EncStoreOut(out.(k8s.Output)) },
		DecOut: func(b []byte) (any, bool) {
			o, ok := DecOutput(b)
			return o, ok
		},
		IsRead: func(in any) bool { return !k8s.IsWrite(in.(k8s.Input)) },
		Unknown: func(in any) any {
			if in.(k8s.Input).Kind == k8s.KWatch {
				return StoreOut{Out: k8s.Output{WFailed: true}}
			}
			return StoreOut{Out: k8s.Output{Err: k8s.EOther}}
		},
		IsUnknown: func(out any) bool {
			o := out.(StoreOut).Out
			return o.Err == k8s.EOther || o.WFailed
		},
	}
}
