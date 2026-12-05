/- Lean-first (no Rocq counterpart).

`checkKV(kv, k, e, keysOnly)` (`examples/mvccfull/mvccfull.go`): returns when the key-value at
`kv` is the model's `e` of the key `k` (`kvMatches`: the key, the create and mod revisions, the
version; a keys-only read's value empty, else the value and the lease), as mvccrand's. It reads the
six visible fields of `*kv` only, so the precondition holds just those (at any fraction; the struct's
runtime cells may be protobuf's, as a watch event's frozen key-value's are, D-W), and gives them back.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.mvccfull.check

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvccfull

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.mvccfull

section model
variable [GooseExts]

/-- **The key-value `v` (key `kk`, value `vv`) is the model's `e` of the key `k`**, as `checkKV`
compares them (`keysOnly`: no value, the lease unchecked). -/
def kvMatches (v : go_etcd_io.etcd.api.v3.mvccpb.KeyValue) (kk vv : GoString) (k : GoString)
    (e : kvRec) (keysOnly : Bool) : Prop :=
  kk = k ∧ v.CreateRevision' = e.create' ∧ v.ModRevision' = e.mod' ∧ v.Version' = e.ver' ∧
    (if keysOnly then vv = [] else vv = e.val' ∧ v.Lease' = e.lease')

end model

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.mvccfull.Assumptions]

/-- See the file header. -/
abbrev checkKV.spec : Prop :=
  ∀ (p : Loc) (v : go_etcd_io.etcd.api.v3.mvccpb.KeyValue) (dq dk dv : DFrac) (kk vv : GoString)
    (k : GoString) (e : kvRec) (keysOnly : Bool),
  kvMatches v kk vv k e keysOnly →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.mvccfull ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Key"] ↦{dq} v.Key' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"CreateRevision"] ↦{dq} v.CreateRevision' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"ModRevision"] ↦{dq} v.ModRevision' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Version"] ↦{dq} v.Version' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Value"] ↦{dq} v.Value' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Lease"] ↦{dq} v.Lease' ∗
      v.Key' ↦*{dk} kk ∗ v.Value' ↦*{dv} vv }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.mvccfull.checkKV)) (Val #p)) (Val #k)) (Val #e)) (Val #keysOnly))
  {{ RET #();
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Key"] ↦{dq} v.Key' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"CreateRevision"] ↦{dq} v.CreateRevision' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"ModRevision"] ↦{dq} v.ModRevision' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Version"] ↦{dq} v.Version' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Value"] ↦{dq} v.Value' ∗
      p.[go_etcd_io.etcd.api.v3.mvccpb.KeyValue, go!"Lease"] ↦{dq} v.Lease' ∗
      v.Key' ↦*{dk} kk ∗ v.Value' ↦*{dv} vv }}

end spec

end mvccfull
end EtcdGrove
end Perennial
