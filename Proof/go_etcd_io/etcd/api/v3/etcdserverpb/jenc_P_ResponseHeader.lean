/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/jenc_P_ResponseHeader.lean` (jsongen's generated
code): below the cycle depth, the pointer non-nil: `jencA_ResponseHeader`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jenc_P_ResponseHeader
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.jencA_ResponseHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem etcdserverpb.jenc_P_ResponseHeader.wp_proof
    (wp_A : etcdserverpb.jencA_ResponseHeader.spec (GF := GF) (hG := hG)) :
    etcdserverpb.jenc_P_ResponseHeader.spec (GF := GF) (hG := hG) := by
  intro b bs p dq h d hd
  wp_start as ⟨Hb, Hcap, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  wp_auto
  all_goals repeat' (first
    | (wp_if_destruct <;> (try (exfalso; simp_all; done)) <;> (try (exfalso; word; done)))
    | wp_auto
    | wp_apply (wp_A _ _ p dq h d (by word)) $$ [$Hb $Hcap $Hp] as %b' ⟨%s, Hb, Hcap, Hp⟩)
  all_goals
    iapply HΦ
    iexists _
    iframe

end proof

end EtcdGrove
end Perennial
