/- Lean-first (no Rocq counterpart).

The proof of `Node.specT` (and `Node.spec`, its instance at no extension): `zap.NewNop()`;
`etcdstart.NewClients(eps, lg)` (at a watch environment `kvNodePreT` says exists: `Call` reads none of
it); on its error `Node` returns; otherwise the client is a client of the view (`kvClient_of_callers`); then
`remote.ServeClient` at the store `kvR G (kvSysT Γ.kv T) kvEop`'s service with `Codec()`
(`codecOk_wireOk`), the system `tok sys := ⌜sys = cli⌝ ∗ levelTok 0` (`newClient` returns the client), and
the operation `opMaybe` (`opMaybe_svcOp`): `op(sys, in)` is `txnwork.Call(cli, in)` across machines
(`Call_dist.spec`), given, by the input's kind (`NodeUpd.lean`), the update `call` takes built from the
slot's `lin`, its result `nodeRQ` (`ansFor` at the good state the update fired at):

- a range, or a read-only transaction: the persistent read update (`lin_readAu`, `callUpd_read`);
- a put, a delete, or a writing transaction `txnPlain` admits (also one the model does not write): the
  update by its operation, fired at most once (`lin_opAu`, `callUpd_write`), the extension's law;
- a transaction the handler's check refuses (`staticRef`): `call` given `Q` false, so it can only
  answer the refusal, which the model allows at every store; `lin` is fired by the node (`lin_stay`);
- a writing transaction with a keep-lease put (`txnKeepW`): the law `nodeKeepWrite_pending.law`
  (`NodeKeep.lean`; P5 pending).

The reply is then remote's answer (`node_answer`: an output the model allows at the update's state, of
`call`'s shape, so its bytes fit a slice), or the unknown output `Output{Err: true}`, which is the store's
(`errOut = errOutput`). Restated 2026-12-06 (kvscw-tw22, #84) over txnwork's `Call.spec`, `kvSysT` and
remote's commit-then-answer `lin`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeKeep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- The slot's update gives `lin`, once. -/
theorem slotUpd_lin (R : RBase GF GSt InM (VIn G) VOut) (x : VIn G) (Ψ : VOut → IProp GF) :
    slotUpd (Gg := hG.goose_globalGS) R x Ψ ⊢ lin (Gg := hG.goose_globalGS) R x Ψ := by
  unfold slotUpd
  split
  · iintro H; iexact H
  · iintro #H; iexact H

theorem Node.wp_proofT (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Call_dist : Call_dist.spec (GF := GF) (hG := hG))
    (wp_ServeClient : ∀ G : InM → Prop, github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := VIn G) (O := VOut))
    (hKeep : nodeKeepWrite_pending.law (GF := GF) (hG := hG)) :
    Node.specT (GF := GF) (hG := hG) := by
  intro G T hT c addr eps epsL
  wp_start as ⟨Heps, Hpre⟩
  iunfold kvNodePreLT at Hpre
  icases Hpre with ⟨Hlt, %htb, Hpre⟩
  iunfold kvNodePreT at Hpre
  icases Hpre with ⟨%Γ, %Hp, #Hm, #Hra⟩
  obtain ⟨hauth, hpl, hAs, hV⟩ := Hp
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptl : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  imodintro
  wp_auto
  wp_apply wp_NewNop as %lg #Hlg
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the package's fact
  ihave #Htracing : tracingOff (GF := GF) $$ []
  · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
    iPkgInit
  wp_apply (wp_NewClients eps epsL lg (Classical.choice hV) htb hpl) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · -- no client: `Node` returns
    obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hcerr
  ihave Hkv := kvClient_of_callers cl epsL (Classical.choice hV) Γ $$ [Hnc Hnp Hm]
  · iframe #
  icases Hkv with ⟨%api, #Hkv⟩
  wp_auto
  ipersist cli
  wp_apply (wp_Codec G (kvSysT Γ.kv T) kvEop) as %cd #Hcd
  wp_apply wp_ServeClient G (RBase.svc (Gg := hG.goose_globalGS) (kvR G (kvSysT Γ.kv T) kvEop)) c addr _ _
    cd _ (fun sys => iprop(⌜sys = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty) #cl⌝ ∗ levelTok 0)) $$ [Hlt]
    as ⟨⟩
  iframe #
  isplitr [Hlt]
  · iapply remoteAddr_kvRG
    iexact Hra
  isplitr [Hlt]
  · iapply codecOk_wireOk $$ Hcd
  isplitr [Hlt]
  · -- the operation: `txnwork.Call` across machines
    iapply opMaybe_svcOp
    unfold opMaybe
    iintro %sys %xv %x %Ψ
    iintro !> %Φr ⟨⟨%Hsys, Hlt⟩, Hiv, Hupd, -⟩ HΦr
    subst Hsys
    isimp only [kvR] at Hiv
    icases Hiv with ⟨%y, %Hxv, #Hy⟩
    subst Hxv
    have hg : GenIn x.1 := x.2.1
    wp_auto
    by_cases hs : staticRef x.1
    · ------------------------------------------------------------------------------------------
      -- a transaction the handler's check refuses: `call` given `Q` false
      obtain ⟨-, -, -, -, hser, -⟩ := genIn_txn x.1 hg hs.1
      ihave Hau := callUpd_ref (GF := GF) Γ.kv x.1 (fun _ => iprop(False)) hs
      iapply wp_fupd
      wp_apply (wp_Call_dist cl api epsL (Classical.choice hV) Γ y x.1 (fun _ => iprop(False))
        hauth hAs hg) $$ [Hlt Hau] as %v ⟨Hlt, Hv⟩
      · iframe #
        iframe
      icases Hv with ⟨%y', %Hv, Hv⟩
      subst Hv
      icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
      · subst Hv
        imodintro
        iapply HΦr
        dsimp only
        iframe Hlt
        isplitr
        · ipureintro; rfl
        iright; ipureintro; rfl
      icases Hv with (%Hst | ⟨%σ, HQ, -⟩)
      rotate_left
      · iexfalso
        iapply callRes_false x.1 σ hs hser
        iexact HQ
      obtain ⟨-, hsh, hall⟩ := Hst
      ihave HL := slotUpd_lin _ x Ψ $$ Hupd
      ihave HL := lin_stay Γ.kv T x Ψ (fun st => (hall st).1) $$ HL
      ihave HL := fupd_mask_mono (E1 := ⊤ \ (kvR (GF := GF) G (kvSysT Γ.kv T) kvEop).Eop)
        CoPset.subseteq_top $$ HL
      imod HL with ⟨%st, #HA, %hgs⟩
      imod (node_answer Γ.kv T x Ψ st y' ym hgs (hall st).2 hsh) $$ HA Hym with HR
      imodintro
      iapply HΦr
      dsimp only
      iframe Hlt
      isplitr
      · ipureintro; rfl
      ileft; iexact HR
    by_cases hK : txnKeepW x.1
    · ------------------------------------------------------------------------------------------
      -- a writing transaction with a keep-lease put: the law (P5)
      iapply wp_fupd
      wp_apply (hKeep G T cl api epsL (Classical.choice hV) Γ y x Ψ hT hauth hAs hK) $$ [Hlt Hupd]
        as %v ⟨Hlt, Hv⟩
      · iframe #
        iframe
      imodintro
      iapply HΦr
      dsimp only
      iframe Hlt
      isplitr
      · ipureintro; rfl
      simp only [kvR]
      iexact Hv
    by_cases hrd : x.1.kind = W64 0 ∨ (x.1.kind = W64 3 ∧ txn.txnReadonly (txW x.1) = true)
    · ------------------------------------------------------------------------------------------
      -- a read: the persistent read update
      have hrd' : x.1.kind = W64 0 ∨ (x.1.kind = W64 3 ∧ txn.txnReadonly (txW x.1) = true ∧
          txn.txnServedLocally (txW x.1) = false) := by
        rcases hrd with h | ⟨hk, hro⟩
        · exact Or.inl h
        · exact Or.inr ⟨hk, hro, (genIn_txn x.1 hg hk).2.2.2.2.1⟩
      have hwk : isWriteK x.1 = false := by
        rcases hrd with h | ⟨hk, hro⟩
        · exact isWriteK_range x h
        · rw [isWriteK_gen x.1 hg]
          exact genIn_readonly_imp x.1 (genIn_chk x.1 hg hk).1 hk hro
      rw [slotUpd_read (kvR (GF := GF) G (kvSysT Γ.kv T) kvEop) hwk]
      icases Hupd with #HL
      ihave Hau : callUpdM Γ.kv x.1 (nodeRQ Γ.kv T x Ψ) $$ []
      · iapply callUpd_read Γ.kv x.1 _ hrd'
        unfold kvReadAu kvAu
        imodintro
        iapply lin_readAu Γ.kv T x Ψ hwk
        iexact HL
      iapply wp_fupd
      wp_apply (wp_Call_dist cl api epsL (Classical.choice hV) Γ y x.1 (nodeRQ Γ.kv T x Ψ)
        hauth hAs hg) $$ [Hlt Hau] as %v ⟨Hlt, Hv⟩
      · iframe #
        iframe
      icases Hv with ⟨%y', %Hv, Hv⟩
      subst Hv
      icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
      · subst Hv
        imodintro
        iapply HΦr
        dsimp only
        iframe Hlt
        isplitr
        · ipureintro; rfl
        iright; ipureintro; rfl
      icases Hv with (%Hst | ⟨%σ, HQ, %Hσ⟩)
      · exact absurd Hst.1 hs
      ihave #HQ := callRes_read x.1 _ σ hrd' $$ HQ
      iunfold nodeRQ at HQ
      icases HQ with ⟨#HA, %hgs⟩
      obtain ⟨ho, hsh⟩ := Hσ hs hgs.1.1 hgs.2
      imod (node_answer Γ.kv T x Ψ (gstOf σ) y' ym hgs.1 ho hsh) $$ HA Hym with HR
      imodintro
      iapply HΦr
      dsimp only
      iframe Hlt
      isplitr
      · ipureintro; rfl
      ileft; iexact HR
    · ------------------------------------------------------------------------------------------
      -- a write: the update by its operation, fired at most once
      have hk0 : x.1.kind ≠ W64 0 := fun h => hrd (Or.inl h)
      have hr : x.1.kind = W64 3 → client.txnRefusal (txW x.1) = none :=
        fun hk => Classical.byContradiction fun h => hs ⟨hk, h⟩
      have h3 : x.1.kind = W64 3 → txn.txnReadonly (txW x.1) = false ∧ txn.txnPlainK (txW x.1) := by
        intro hk
        have hro : txn.txnReadonly (txW x.1) = false := by
          cases h : txn.txnReadonly (txW x.1)
          · rfl
          · exact absurd (Or.inr ⟨hk, h⟩) hrd
        refine ⟨hro, Classical.byContradiction fun hp => hK ⟨hk, hr hk, hro, hp⟩⟩
      ihave HL := slotUpd_lin _ x Ψ $$ Hupd
      ihave Hau : callUpdM Γ.kv x.1 (nodeRQ Γ.kv T x Ψ) $$ [HL]
      · iapply callUpd_write Γ.kv x.1 _ hg hk0 h3
        iapply lin_opAu Γ.kv T x Ψ hk0 hr (hT x)
        iexact HL
      iapply wp_fupd
      wp_apply (wp_Call_dist cl api epsL (Classical.choice hV) Γ y x.1 (nodeRQ Γ.kv T x Ψ)
        hauth hAs hg) $$ [Hlt Hau] as %v ⟨Hlt, Hv⟩
      · iframe #
        iframe
      icases Hv with ⟨%y', %Hv, Hv⟩
      subst Hv
      icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
      · subst Hv
        imodintro
        iapply HΦr
        dsimp only
        iframe Hlt
        isplitr
        · ipureintro; rfl
        iright; ipureintro; rfl
      icases Hv with (%Hst | ⟨%σ, HQ, %Hσ⟩)
      · exact absurd Hst.1 hs
      ihave HQ := callRes_write x.1 _ σ hg hk0 (fun hk => (h3 hk).1) $$ HQ
      iunfold nodeRQ at HQ
      icases HQ with ⟨#HA, %hgs⟩
      obtain ⟨ho, hsh⟩ := Hσ hs hgs.1.1 hgs.2
      imod (node_answer Γ.kv T x Ψ (gstOf σ) y' ym hgs.1 ho hsh) $$ HA Hym with HR
      imodintro
      iapply HΦr
      dsimp only
      iframe Hlt
      isplitr
      · ipureintro; rfl
      ileft; iexact HR
  · -- the client's system: the client
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iframe Hlt
    ipureintro; rfl

/-- `Node.spec`: `Node.specT` at no extension (its law is trivial). -/
theorem Node.wp_proof (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Call_dist : Call_dist.spec (GF := GF) (hG := hG))
    (wp_ServeClient : ∀ G : InM → Prop, github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := VIn G) (O := VOut))
    (hKeep : nodeKeepWrite_pending.law (GF := GF) (hG := hG)) :
    Node.spec (GF := GF) (hG := hG) := by
  intro G c addr eps epsL
  exact Node.wp_proofT wp_NewNop wp_NewClients wp_Codec wp_Call_dist wp_ServeClient hKeep G
    (fun _ => iprop(True)) (fun _ _ => by iintro -; imodintro; itrivial) c addr eps epsL

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
