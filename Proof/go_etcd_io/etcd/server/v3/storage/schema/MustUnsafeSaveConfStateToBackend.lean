/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/MustUnsafeSaveConfStateToBackend.lean`
(ax-codec item 3, 2026-12-03; until then a trust-boundary axiom, the function names-only): the value is
`json.Marshal(confState)` over the encoding/json model (`encoding.json.MarshalConfStatePtr`: the
generated `ConfState.JSONModelMarshalPtr`, at most `25 n + 128` bytes, no error, so no panic), handed
with the `Meta` bucket and the `confState` key (`schema`'s package facts) to the put's triple.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.MustUnsafeSaveConfStateToBackend
public import Spec.encoding.json.MarshalConfStatePtr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

set_option goose.wp.extras true

theorem schema.MustUnsafeSaveConfStateToBackend.wp_proof
    (hM : encoding.json.MarshalConfStatePtr.spec (GF := GF) (hG := hG)) :
    schema.MustUnsafeSaveConfStateToBackend.spec (GF := GF) (hG := hG) := by
  intro lg tx cs n R Q
  wp_start as ⟨Hcs, HR, #HPut⟩
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%ck, #Hck, #Hckb⟩, -⟩
  ihave #Hjs : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  wp_auto
  wp_apply (hM cs n) $$ [$Hcs] as %d ⟨%vb, Hd, %Hvb⟩
  ipersist Hd
  try wp_auto
  wp_bind (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #mb)) (Val #ck))
    (Val #d))
  iapply HPut $$ [HR]
  · iframe
    isplit
    · iexact Hckb
    isplit
    · iexact Hd
    ipureintro; exact Hvb
  inext
  iintro HQ
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
