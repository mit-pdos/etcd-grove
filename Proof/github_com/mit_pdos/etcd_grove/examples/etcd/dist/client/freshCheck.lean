/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/freshCheck.lean`: the revision read before is entered in the member's request table with the
request's ticket (`healthTab_ask`), so a healthy answer gives the member's floor past it (`healthProto_fresh`), which
bounds the serializable read. Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.freshCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthGet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.revision
public import Spec.go_etcd_io.etcd.client.v3.WithSerializable
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem freshCheck.wp_proof
    (wp_healthGet : healthGet.spec (GF := GF) (hG := hG))
    (wp_revision : revision.spec (GF := GF) (hG := hG))
    (wp_WithSerializable : WithSerializable.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    freshCheck.spec (GF := GF) (hG := hG) := by
  intro reader member hep path tr cnt γk fl _ hp
  wp_start as ⟨Hlt, #Hupd, #Hrd, #Hm, #Htr, #Hcnt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iunfold healthMember at Hm
  icases Hm with ⟨%g, #Hmc, #Hh⟩
  iunfold healthHttpAt at Hh
  icases Hh with ⟨%hhost, %pfl, %γt, #Htab, #Hproto⟩
  have hhd : path.head? = some (W8 47) := by
    simp only [etcdhttp.healthLinPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  ihave #Hnil := optsAt_nil (GF := GF)
  (try wp_auto)
  -- `before`: every later state of the store has at least that revision
  wp_apply (wp_revision reader slice.nil false γk fl 0 (fun σ => healthEntry (Gg := hG.goose_globalGS) γk σ.rev))
    $$ [$Hlt] as %before %ok ⟨Hlt, Hb⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe #
    isplitl []
    · ileft; ipureintro; trivial
    iright
    iunfold healthRevUpd at Hupd
    iexact Hupd
  cases ok
  · (try wp_auto)
    iapply HΦ; iframe Hlt
  ihave ⟨%σ, HQ, %Hσ⟩ := Hb $$ %rfl
  icases HQ with (%hbad | #Hent)
  · exact absurd hbad (by decide)
  (try wp_auto)
  -- the request, entered with that revision
  have hask : healthTabAt (Gg := hG.goose_globalGS) γt γk ∗ healthEntry (Gg := hG.goose_globalGS) γk σ.rev ⊢
      |={⊤}=> ∃ t, dghostVar t (DFrac.own 1) () ∗ ghostMapElem γt t .discard σ.rev :=
    healthTab_ask (Gg := hG.goose_globalGS) γt γk σ.rev ⊤ CoPset.subseteq_top
  imod hask $$ [$Htab $Hent]
    with ⟨%t, Ht, #Hel⟩
  wp_apply (wp_healthGet tr hep path (healthProto pfl γt g) t hhost hhd (fun h => h)) $$ [Ht]
    as %st %ok2 #Hres
  · iframe #
    isplitl [Ht]
    · iunfold http.reqTicket; iexact Ht
    imodintro; iapply healthProto_req
  cases ok2
  · (try wp_auto)
    iapply HΦ; iframe Hlt
  ihave ⟨%w, #Hw⟩ := Hres $$ %rfl
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · (try wp_auto)
    iapply HΦ; iframe Hlt
  -- healthy: the member's floor is past it
  icases Hw with ⟨Hfr, -⟩
  ihave #Hfr' := Hfr $$ %(And.intro hp (by first | trivial | assumption))
  iunfold healthFr at Hfr'
  ihave #Hfl := Hfr' $$ %σ.rev Hel
  wp_apply wp_WithSerializable as %f #Hf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  ihave #Hopts : optsAt optsSl ([withSerializableM] : List (OpFull → OpFull)) $$ []
  · iunfold optsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f' %g' %Hf' %Hg
    rcases i with _ | i
    · cases Hf'; cases Hg; iexact Hf
    · simp at Hf'
  wp_apply (wp_revision member optsSl true γk (kvFloorSeen g) (σ.rev + 1) (fun _ => iprop(True)))
    $$ [$Hlt] as %after %ok3 ⟨Hlt, Ha⟩
  · iframe #
    simp only [↓reduceIte]
    iframe Hopts
    ileft; ipureintro; trivial
  cases ok3
  · (try wp_auto)
    iapply HΦ; iframe Hlt
  ihave ⟨%σ2, -, %Hσ2⟩ := Ha $$ %rfl
  (try wp_auto)
  obtain ⟨hb, hbf, -⟩ := Hσ
  obtain ⟨ha, haf, hle⟩ := Hσ2
  unfold kvRevFits at hbf haf
  have hnlt : ¬ sint.Z after < sint.Z before := by
    rw [hb, ha]; word
  simp only [hnlt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  iunfold isHealthCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (healthCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold healthCountInv at Hinv
  icases Hinv with ⟨%fr, %l, Hfr, Hl⟩
  (try wp_auto)
  wp_apply wp_Unlock γ _ (healthCountInv cnt) $$ [Hown Hfr Hl]
  · iframe Hmu Hown
    inext
    iapply healthCountInv_close cnt (fr + W64 1) l
    iframe Hfr Hl
  (try wp_auto)
  iapply HΦ; iframe Hlt

end

end etcd_dist_client
end EtcdGrove
end Perennial
