package dist

// The store workload's wire: the driver's Input and Output (examples/k8s/etcd3, through its
// export.go) as bytes, every field in order through examples/etcd/dist/enc, but the Output's Raw
// (what the store returned, which only Kubernetes' own checker reads, and the orchestrator does not
// run it: realCheck_of_shared), which is not sent: the orchestrator's Outputs have an empty Raw. The
// API server also says whether the store answered etcd's "compacted" (Compacted), read off the
// store's own answer. (Until D2, 2026-11-29: the Raw was sent in an encoding of the values the
// store returns, typed-nil pointers included, each decoding to one reflect.DeepEqual to it (T1,
// K10-8); before K10-8, the API server re-decoded it and flagged a Raw that did not survive (RawOK).)

import (
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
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

// encOutput is o's encoding, Compacted last (the Output's Raw is not sent: D2).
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
