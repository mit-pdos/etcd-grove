/- Lean-first (no Rocq counterpart).

The proof of `NodeNS` (`NodeNS.specWith (kvNodePreNsL G)`, etcd-grove#100): `Node.wp_proofT` through the namespace
wrapper. `etcdstart.NewClients` leaves the client's `KV` field owned (`NewClients.specO`, `kvFieldO`); its `*kv`
is a client of the members' KV (`isKv`, from the members' registrations), so the view at the empty prefix
(`EtcdGrove.client.kvViewRaw.law`); `Ordered(c, cli.KV)` is the ordering view under `"ns/"` (`Ordered.spec`, #101
item 8), at the floor `revSeen γr` (a revision the store has reached, at the store's revision counter `γr`), stored
back into the field, which is then read-only (`kvCliNs`). Then `remote.ServeClient` at the store
`kvSysNs Γ.kv γr gstOfNs` (the cluster's KV, every key under the namespace, seen through the view), the operation
`txnwork.Call` through the view (`Call_ns.spec`), its update built from the slot's `lin` by kind (`NodeUpdNs.lean`:
a get's and a transaction's checked, `lin_readAuO`, `lin_opAuO`, so that `OrderViolation` is never called).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeWith
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallNs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Ordered
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpdNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit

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

/-- A `*kv` over the members' addresses is a client of their KV (`isKv_of_kvClientAt`'s, from the object). -/
theorem isKv_of_objAt (api : Loc) (eps : List GoString) (Γ : DistView) (hauth : Γ.auth = false) :
    EtcdGrove.kvObjAt (GF := GF) api eps ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      EtcdGrove.client.isKv api Γ.kv false := by
  iintro ⟨#Hobj, #Hms⟩
  ihave #Hv := kvViewAt_of_members Γ hauth eps $$ Hms
  unfold EtcdGrove.client.isKv
  iexists eps
  iframe Hobj
  isplitl []
  · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) (Φ := fun _ a => kvViewAt a Γ.kv)
      (Ψ := fun _ a => EtcdGrove.client.kvRegsV a Γ.kv) (l := eps) (fun _ => kvViewAt_regs _ _)) $$ Hv
  unfold EtcdGrove.client.kvDupNR kvWriteNR
  iright
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_put a Γ.kv) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_del a Γ.kv) eps) $$ Hv
  isplitl []
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_txn a Γ.kv) eps) $$ Hv
  · iapply (isGrpcRpcsNR_of_each _ (fun a => kvViewAt (GF := GF) a Γ.kv)
      (fun a => kvViewAt_range a Γ.kv) eps) $$ Hv

/-- The slot's update gives `lin`, once (`Node.lean`'s `slotUpd_lin`). -/
theorem slotUpd_linNs (R : RBase GF GSt InM (VIn G) VOut) (x : VIn G) (Ψ : VOut → IProp GF) :
    slotUpd (Gg := hG.goose_globalGS) R x Ψ ⊢ lin (Gg := hG.goose_globalGS) R x Ψ := by
  unfold slotUpd
  split
  · iintro H; iexact H
  · iintro #H; iexact H

/-- An operation at the namespaced view, shared by the direct and proxied clients.
The view already includes the ordering check at the cluster's revision counter. -/
theorem wp_callSlotNs (wp_Call : Call_ns.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (cl : Loc) (γk : KVNames) (γr : GName) (y : Input) (x : VIn G) (Ψ : VOut → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      inOwn y x.1 ∗ kvCliNs cl γk (revSeen (GF := GF) γr) ∗ sortNamesOk ∗
      slotUpd (Gg := hG.goose_globalGS) (kvR G (sysNs γk γr) kvEop) x Ψ }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call)) (Val #cl))
        (Val #(boxIn y)))
    {{ (v : GoInterface), RET #v; levelTok 0 ∗
      ((∃ o, (kvR G (sysNs γk γr) kvEop).ovAt v o ∗ Ψ o) ∨
        ⌜v = (kvR (GF := GF) G (sysNs γk γr) kvEop).unk x⌝) }} := by
  iintro %Φr ⟨#Ptl, #Pcli, Hlt, #Hy, #Hkc, #Hsn, Hupd⟩ HΦr
  have hg : GenIn x.1 := x.2.1
  by_cases hs : staticRef x.1
  · ------------------------------------------------------------------------------------------
    -- a transaction the handler's check refuses: `call` given `Q` false
    obtain ⟨-, -, -, -, hser, -⟩ := genIn_txn x.1 hg hs.1
    ihave Hau := callUpdNs_ref (GF := GF) γk (revSeen (GF := GF) γr) x.1 (fun _ => iprop(False)) hg hs
    iapply wp_fupd
    wp_apply (wp_Call cl γk (revSeen (GF := GF) γr) y x.1 (fun _ => iprop(False)) hAs hg) $$ [Hlt Hau]
      as %v ⟨Hlt, Hv⟩
    · iframe #
      iframe
    icases Hv with ⟨%y', %Hv, Hv⟩
    subst Hv
    icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
    · subst Hv
      imodintro
      iapply HΦr
      iframe Hlt
      iright; ipureintro; rfl
    icases Hv with (%Hst | ⟨%σ, HQ, -⟩)
    rotate_left
    · iexfalso
      iapply callResNs_false x.1 σ hs hser
      iexact HQ
    obtain ⟨-, hsh, hall⟩ := Hst
    ihave HL := slotUpd_linNs _ x Ψ $$ Hupd
    ihave HL := lin_stayNs γk γr x Ψ (fun st => (hall st).1) $$ HL
    ihave HL := fupd_mask_mono (E1 := ⊤ \ (kvR (GF := GF) G (sysNs γk γr) kvEop).Eop)
      CoPset.subseteq_top $$ HL
    imod HL with ⟨%st, #HA, %hgs⟩
    imod (node_answerNs γk γr x Ψ st y' ym hgs (hall st).2 hsh) $$ HA Hym with HR
    imodintro
    iapply HΦr
    iframe Hlt
    ileft; iexact HR
  have hK : ¬ txnKeepW x.1 := not_txnKeepW x.1 hg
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
    rw [slotUpd_read (kvR (GF := GF) G (sysNs γk γr) kvEop) hwk]
    icases Hupd with #HL
    ihave Hau : callUpdNs γk (revSeen (GF := GF) γr) x.1 (nodeRQNs γk γr x Ψ) $$ []
    · iapply callUpdNs_read γk (revSeen (GF := GF) γr) x.1 _ hrd'
      iapply lin_getUpdO γk γr x Ψ hwk
      imodintro
      iexact HL
    iapply wp_fupd
    wp_apply (wp_Call cl γk (revSeen (GF := GF) γr) y x.1 (nodeRQNs γk γr x Ψ) hAs hg) $$ [Hlt Hau]
      as %v ⟨Hlt, Hv⟩
    · iframe #
      iframe
    icases Hv with ⟨%y', %Hv, Hv⟩
    subst Hv
    icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
    · subst Hv
      imodintro
      iapply HΦr
      iframe Hlt
      iright; ipureintro; rfl
    icases Hv with (%Hst | ⟨%σ, HQ, %Hσ⟩)
    · exact absurd Hst.1 hs
    ihave #HQ := callResNs_read x.1 _ σ hrd' $$ HQ
    iunfold nodeRQNs at HQ
    icases HQ with ⟨#HA, %hgs⟩
    obtain ⟨ho, hsh⟩ := Hσ hgs.2.1 hs hgs.1.1 hgs.2.2
    imod (node_answerNs γk γr x Ψ (gstOfNs σ) y' ym hgs.1 ho hsh) $$ HA Hym with HR
    imodintro
    iapply HΦr
    iframe Hlt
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
    ihave HL := slotUpd_linNs _ x Ψ $$ Hupd
    ihave Hau : callUpdNs γk (revSeen (GF := GF) γr) x.1 (nodeRQNs γk γr x Ψ) $$ [HL]
    · by_cases hk3 : x.1.kind = W64 3
      · iapply callUpdNs_txnW γk (revSeen (GF := GF) γr) x.1 _ hk3 (h3 hk3)
        iapply lin_opAuO γk γr x Ψ hk0 hr
        iexact HL
      · iapply callUpdNs_write γk (revSeen (GF := GF) γr) x.1 _ hg hk0 hk3
        iapply lin_opAuNs γk γr x Ψ hk0 hr
        iexact HL
    iapply wp_fupd
    wp_apply (wp_Call cl γk (revSeen (GF := GF) γr) y x.1 (nodeRQNs γk γr x Ψ) hAs hg) $$ [Hlt Hau]
      as %v ⟨Hlt, Hv⟩
    · iframe #
      iframe
    icases Hv with ⟨%y', %Hv, Hv⟩
    subst Hv
    icases Hv with (%Hv | ⟨%ym, #Hym, Hv⟩)
    · subst Hv
      imodintro
      iapply HΦr
      iframe Hlt
      iright; ipureintro; rfl
    icases Hv with (%Hst | ⟨%σ, HQ, %Hσ⟩)
    · exact absurd Hst.1 hs
    ihave HQ := callResNs_write x.1 _ σ hg hk0 (fun hk => (h3 hk).1) $$ HQ
    iunfold nodeRQNs at HQ
    icases HQ with ⟨#HA, %hgs⟩
    obtain ⟨ho, hsh⟩ := Hσ hgs.2.1 hs hgs.1.1 hgs.2.2
    imod (node_answerNs γk γr x Ψ (gstOfNs σ) y' ym hgs.1 ho hsh) $$ HA Hym with HR
    imodintro
    iapply HΦr
    iframe Hlt
    ileft; iexact HR

theorem NodeNS.wp_proof (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.specO (GF := GF) (hG := hG))
    (wp_Ordered : Ordered.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Call : Call_ns.spec (GF := GF) (hG := hG))
    (wp_ServeClient : ∀ G : InM → Prop, github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := VIn G) (O := VOut))
    (hRaw : EtcdGrove.client.kvViewRaw.law (GF := GF) (hG := hG)) (G : InM → Prop) :
    NodeNS.specWith (GF := GF) (hG := hG) (kvNodePreNsL (GF := GF) (ρ := ρ) G) := by
  intro c addr eps epsL
  wp_start as ⟨Heps, Hpre⟩
  iunfold kvNodePreNsL at Hpre
  icases Hpre with ⟨Hlt, %htb, Hpre⟩
  iunfold kvNodePreNs at Hpre
  icases Hpre with ⟨%Γ, %γr, %Hp, #Hm, #Hra⟩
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
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs
    isplitl [] <;> iPkgInit
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  imod (revSeen_0 (GF := GF) γr) with #HR0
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
  icases Hcl with (⟨%Hcerr, Hkf⟩ | %Hcfail)
  rotate_left
  · -- no client: `NodeNS` returns
    obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hcerr
  iunfold EtcdGrove.kvFieldO at Hkf
  icases Hkf with ⟨%api, HKV, #Hobj, -⟩
  ihave #Hkv := isKv_of_objAt api epsL Γ hauth $$ [Hobj Hm]
  · iframe #
  ihave #HkvW := EtcdGrove.client.isKv_W api Γ.kv none false $$ Hkv
  ihave #Hraw := hRaw api ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty, #api⟩ Γ.kv none false rfl
    $$ [Pcli HkvW]
  · iframe #
  wp_auto
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨htb⟩
  wp_apply (wp_Ordered c ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty, #api⟩ Γ.kv none false
      (revSeen (GF := GF) γr))
    as %r #Hr
  · iframe #
  ipersist HKV
  ihave #Hkc : kvCliNs (GF := GF) cl Γ.kv (revSeen (GF := GF) γr) $$ []
  · iunfold kvCliNs
    iexists r
    iframe #
    iExactEq Hr
    rfl
  ipersist cli
  wp_apply (wp_Codec G (sysNs Γ.kv γr) kvEop) as %cd #Hcd
  wp_apply wp_ServeClient G (RBase.svc (Gg := hG.goose_globalGS) (kvR G (sysNs Γ.kv γr) kvEop)) c addr _ _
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
  · -- the operation: `txnwork.Call` through the view
    iapply opMaybe_svcOp
    unfold opMaybe
    iintro %sys %xv %x %Ψ
    iintro !> %Φr ⟨⟨%Hsys, Hlt⟩, Hiv, Hupd, -⟩ HΦr
    subst Hsys
    isimp only [kvR] at Hiv
    icases Hiv with ⟨%y, %Hxv, #Hy⟩
    subst Hxv
    wp_auto
    wp_apply (wp_callSlotNs wp_Call hAs cl Γ.kv γr y x Ψ) $$ [$Ptl $Pcli $Hlt $Hy $Hkc $Hsn $Hupd]
      as %v ⟨Hlt, Hv⟩
    iapply HΦr
    dsimp only
    iframe Hlt
    isplitr
    · ipureintro; rfl
    iExactEq Hv
    rfl
  · -- the client's system: the client
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iframe Hlt
    ipureintro; rfl

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
