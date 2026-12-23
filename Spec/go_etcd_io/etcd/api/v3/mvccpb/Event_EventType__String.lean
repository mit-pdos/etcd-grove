/-
`Event_EventType.String()` (k8s 7f-5a-P: the etcd3 watcher's `parseEvent` calls `e.Type.String()`): some
string, once mvccpb is initialized (`String` reads the enum's descriptor, which `file_kv_proto_init` fills;
unknown values print as numbers). A value method (`kv.pb.go:50`), so the call loads the field and passes the
value. Go evidence: `examples/premisefix/eventtypestr/`. Proved over the trusted model
(`Proof/go_etcd_io/etcd/api/v3/mvccpb/Event_EventType__String.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev mvccpb.Event_EventType.String.spec : Prop :=
  ∀ (t : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.mvccpb }}
    (App (Val (t @!! go_etcd_io.etcd.api.v3.mvccpb.Event_EventType.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
