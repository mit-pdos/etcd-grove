/- The metadata map for an authentication token. -/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.context.LibKeys

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI google_golang_org.grpc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `metadata.New` makes a one-element slice even when the token itself is empty. -/
abbrev metadata.New.spec : Prop :=
  ∀ (mp : Loc) (t : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗
      mp ↦$ ({[go!"token" := t]} : GMap GoString GoString) }}
    (App (Val (@! google_golang_org.grpc.metadata.New)) (Val #mp))
  {{ (md : Loc), RET #md;
      metadata.transportMDRaw (interface.mkOk google_golang_org.grpc.metadata.MD.ty #md)
        (fun k => if k = go!"token" then some [t] else none) }}

end Perennial.EtcdGrove
