/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseClaimCurrent.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the `Load` of `leaseClaimLatest` in the claim
fields' invariant, and a read of the read-only claim it names. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseClaimCurrent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.LeaseClaimCurrent.wp_proof :
    EtcdServer.LeaseClaimCurrent.spec (GF := GF) (hG := hG) := by
  intro s γcl D claim h E γr Ps γl0 hγ
  subst hγ
  wp_start as ⟨#Hci, Hh, #Hainv, #HPs⟩
  (try wp_auto)
  wp_apply (srvClaimLatest_wp_loadF s E γr Ps h) $$ [Hh] as %pl ⟨%c, #Hpo, %Hag, %HPc, Hh⟩
  · iframe #; iframe Hh
  (try wp_auto)
  iunfold claimPtrAt at Hpo
  icases Hpo with (⟨%Hnil, %Hc0⟩ | ⟨%lc, #Hc, %Hn⟩)
  · subst Hnil
    (try wp_auto)
    iapply HΦ
    iframe Hh
    ipureintro
    refine ⟨?_, ?_⟩
    · cases h with
      | none => trivial
      | some cl =>
        intro hne
        have := Hag cl rfl
        subst this; subst Hc0
        exact (decide_eq_false hne).symm
    · -- (T3′) the latest claim `0`: an answer `true` only for the claim `0`
      intro hb
      exact absurd hb (by simp)
  · ihave ⟨Hr, %Hrnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hc
    iStructNamed Hr
    (try wp_auto)
    (try wp_if_destruct)
    · exact absurd rfl Hrnn
    · (try wp_auto)
      iapply HΦ
      iframe Hh
      ipureintro
      refine ⟨?_, ?_⟩
      · cases h with
        | none => trivial
        | some cl =>
          intro _
          have := Hag cl rfl
          subst this; subst Hn
          exact decide_eq_decide.mpr eq_comm
      · -- (T3′) an answer `true`: the claim is the latest, which the floor bounds
        intro hb P hP
        have hP' := HPc P hP
        have hb' := of_decide_eq_true hb
        subst Hn
        rw [← hb']; exact hP'

end proof

end EtcdGrove
end Perennial
