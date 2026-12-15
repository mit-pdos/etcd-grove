/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newApplierV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newApplierV3Backend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QuotaShape
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newAuthApplierV3

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.newApplierV3.wp_proof
    (hB : apply.newApplierV3Backend.spec (GF := GF) (hG := hG))
    (hQ : apply.newQuotaApplierV3.specWithQuota (GF := GF) (hG := hG))
    (hA : apply.newAuthApplierV3.spec (GF := GF) (hG := hG)) :
    apply.newApplierV3.spec (GF := GF) (hG := hG) := by
  intro opts Hbuq
  wp_start as ⟨#Hlg, #HB⟩
  wp_auto
  wp_apply (hB opts) $$ [] as %b ⟨⟨%pb, %Hpb, #Hpbo⟩, #Hb⟩
  wp_apply (hQ opts.Logger' opts.QuotaBackendBytesCfg' opts.Backend' b Hbuq) $$ [$Hlg $HB]
    as %q ⟨⟨%pq, %Hpq, #Hpqf⟩, #Hq⟩
  wp_apply (hA opts.AuthStore' q opts.Lessor') $$ [] as %p ⟨#Hpaf, #Hpas, #Hple, #HpA, #Hp⟩
  iapply HΦ
  isplitr
  · iunfold apply.baseShape
    iexists p, pq, pb
    subst Hpb Hpq
    iframe Hpaf Hpqf Hpbo
    iunfold apply.quotaIs at Hpqf
    icases Hpqf with ⟨#Happ, -⟩
    iframe Happ
    ipureintro; rfl
  isplitr
  · iintro !> %E %Ch #Hopts
    ihave #Hok := Hopts
    iunfold apply.backendOptsOk at Hok
    icases Hok with ⟨-, -, -, -, #Hle, #Has, -⟩
    ihave #Hb' := Hb $$ %E Hopts
    ihave #Hq' := Hq $$ %E %Ch %.backend Hb'
    simp only [apply.baseChain]
    iapply Hp $$ %E %Ch %(.quota .backend) Has Hle Hq'
  -- (E3k) the auth layer
  iintro !> %E %Ch #Hopts
  ihave #Hok := Hopts
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, #Hle, #Has, -⟩
  ihave #HA := HpA $$ %E Has Hle
  iunfold apply.baseAuth
  iexists p, q
  iframe HA Hpas Hple
  isplitr
  · ipureintro; rfl
  -- (item 7b) at every window: `backendOptsOk` does not read `E.win`
  iunfold apply.applierSpecW
  iintro !> %w
  ihave #Hopts' := apply.backendOptsOk_win E w opts $$ Hopts
  ihave #Hb' := Hb $$ %{ E with win := w } %Ch Hopts'
  iapply Hq $$ %{ E with win := w } %Ch %.backend Hb'

end proof

end EtcdGrove
end Perennial
