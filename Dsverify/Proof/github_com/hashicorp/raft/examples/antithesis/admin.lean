/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.admin`'s proof (the restricted admin), as the kit's (`hraftnet/admin.lean`) over the
deployment's codec: the servers' connections, then forever a random sleep, the server to ask
(`hraftnet.AdminTarget`, over `antCodec`), a leadership transfer (to "" or to a random server: the
kit's `admin_dep`, kind 4), its call; the answer is dropped. The snapshot branch is dead
(`tracer.ScopeSnapshots` is false).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.admin
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.AdminTarget
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerConns
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Rnd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerID
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerAddr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.APITimeout
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Conn__Call
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecApi
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open github_com.hashicorp.raft.examples.hraftnet (HK adminCtx adminReq admin_dep adminMeths adminMeths_len
  adminAns AdminArgsV adminArgsOwn encAdminArgs adminReq_length apiSvcK sidOf)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (ptrI)

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [bvi : go.BasicIntoValInj] [net.rpc.Assumptions]

set_option goose.wp.extras true

theorem admin.wp_proof (wp_ServerConns : hraftnet.ServerConns.spec (GF := GF) (hG := hG))
    (wp_Rnd : hraftnet.Rnd.spec (GF := GF))
    (wp_AdminTarget : hraftnet.AdminTarget.spec (GF := GF))
    (wp_ServerID : hraftnet.ServerID.spec (GF := GF))
    (wp_ServerAddr : hraftnet.ServerAddr.spec (GF := GF))
    (wp_APITimeout : hraftnet.APITimeout.spec (GF := GF))
    (wp_Call : hraftnet.rpctransport.Conn.Call.spec (GF := GF) (hG := hG)) :
    admin.spec (GF := GF) := by
  intro K v adminMs hms
  wp_start as ⟨#Hcod, #Hd, #Hac, %Hrb⟩
  have hns1 := K.hD.ns_pos
  have hns2 : K.D.ns ≤ 255 := K.hD.ns_le
  ihave #Hac' := Hac
  iunfold adminCtx at Hac'
  icases Hac' with ⟨%Hss, #Hra, -⟩
  ihave #Hpkh : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  ihave #Hpkr : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (wp_ServerConns K.W v K.D) as %csl ⟨%ps, Hcsl, %Hpl, #Hcs⟩
  · iframe #; ipureintro; exact Hrb
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hcsl with #Hcsl
  imodintro
  ihave %Hclen := ownSlice_len _ _ _ $$ Hcsl
  have hsl : sint.Z csl.len = K.D.ns := by have h1 := Hclen.1; rw [Hpl] at h1; word
  have hn : uint.Z csl.len = K.D.ns := by word
  have hpos : 0 < uint.Z csl.len := by rw [hn]; omega
  have hms1 : 0 < uint.Z (adminMs + W64 1) := by word
  (try wp_auto)
  wp_for
  wp_apply (wp_Rnd (adminMs + W64 1) hms1) as %t0 -
  wp_apply time.wp_Sleep
  (try wp_auto)
  wp_apply (wp_AdminTarget antCodec K csl ps enc_AdminArgs dec_StatusReply) as %j %Hj
  · iframe #; ipureintro; exact Hpl
  (try wp_auto)
  ipersist «$r0»
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (ap : Loc) (v' : AdminArgsV) (dq : DFrac),
      args_ptr ↦ ap ∗ ap ↦{dq} hraftnet.service.AdminArgs.mk v'.id v'.addr ∗
      (∃ s : Nat, ⌜adminReq K.D.ns 4 s v'⌝) ∗ n_ptr ↦ csl.len)))
    $$ [args n] [-]
  · wp_apply (wp_Rnd (W64 2) (by decide)) as %y -
    wp_if_destruct
    · wp_apply (wp_Rnd csl.len hpos) as %x %Hx
      have hx : uint.Z x < K.D.ns := by rw [← hn]; exact Hx
      have hs1 : 1 ≤ uint.nat (W64 1 + x) ∧ uint.nat (W64 1 + x) ≤ K.D.ns := by constructor <;> word
      have hsx : W64 (((uint.nat (W64 1 + x) : Nat)) : Int) = W64 1 + x := by word
      wp_apply wp_ServerID
      wp_apply wp_ServerAddr
      (try wp_auto)
      isplitr; · itrivial
      iexists «$r0_ptr», ⟨sidOf (W64 1 + x), sidOf (W64 1 + x)⟩, DFrac.own 1
      iframe args «$r0»
      iframe n
      iexists uint.nat (W64 1 + x)
      ipureintro
      exact ⟨hs1.1, hs1.2, hns2, Or.inl (by rw [hsx])⟩
    · (try wp_auto)
      isplitr; · itrivial
      iexists «$r0_ptr», ⟨[], []⟩, _
      iframe args «$r0»
      iframe n
      iexists 1
      ipureintro
      exact ⟨Nat.le_refl 1, hns1, hns2, Or.inr ⟨rfl, rfl⟩⟩
  iintro %v ⟨%hv, %ap, %v', %dq, args, Hap, ⟨%s, %Hreq⟩, n⟩
  subst hv
  ipersist Hap
  (try wp_auto)
  wp_alloc rp as Hrp
  (try wp_auto)
  wp_apply wp_APITimeout as %dd -
  have hjn : uint.nat j - 1 < K.D.ns := by word
  obtain ⟨p, hp⟩ : ∃ p, ps[uint.nat j - 1]? = some p :=
    ⟨_, List.getElem?_eq_getElem (by rw [Hpl]; exact hjn)⟩
  have hs : 0 ≤ sint.Z (j - W64 1) ∧ sint.Z (j - W64 1) < sint.Z csl.len := by
    constructor <;> word
  rw [ite_eq_left hs]
  have hidx : (sint.Z (j - W64 1)).toNat = uint.nat j - 1 := by word
  wp_apply wp_load_slice_index csl (sint.Z (j - W64 1)) _ DfracDiscarded p hs.1 $$ [Hcsl] as -
  · iframe Hcsl; ipureintro; rw [hidx]; exact hp
  ihave #Hc := BigSepL.bigSepL_lookup hp $$ Hcs
  ihave ⟨%M, %HM, #Hdep⟩ := admin_dep K 4 s (by decide) v' Hreq $$ Hac
  have hgd : adminMeths.getD 4 go!"" = go!"API.LeadershipTransfer" := rfl
  rw [hgd] at HM
  wp_apply (wp_Call p K.W (K.D.srvA.getD (uint.nat j - 1) go!"") go!"API.LeadershipTransfer" go!"API" M
      (apiSvcK K) (ptrI hraftnet.service.AdminArgs.ty ap) (ptrI hraftnet.service.AdminReply.ty rp) adminAns
      iprop(True) iprop(rp ↦ (Perennial.zero_val hraftnet.service.AdminReply)) (fun _ _ => iprop(True))
      antCodec dd iprop(True))
    $$ [$Hc $Hcod Hrp] as %r -
  · isplitr
    · ipureintro
      refine ⟨HM, ?_, by simp [ptrI, interface.mkOk]⟩
      rw [Hss.1 (uint.nat j) go!"API" (by word) (by word)]
      simp [hraftnet.rpctransport.svcName]
    isplitr
    · ipureintro; exact adminMeths_len _ (by simp [adminMeths])
    isplitr
    · itrivial
    isplitr
    · iintro -
      iapply (enc_AdminArgs ap DfracDiscarded (hraftnet.service.AdminArgs.mk v'.id v'.addr) v')
      iframe Hap
      isplitr
      · unfold adminArgsOwn; ipureintro; exact ⟨rfl, rfl⟩
      iintro - -
      isplitr
      · ipureintro; exact adminReq_length _ _ _ v' Hreq
      isplitl
      · iexact Hdep
      itrivial
    iframe Hrp
    imodintro
    simp only [adminAns]
    iintro HD %rep %Hrep
    obtain ⟨r, rfl⟩ := Hrep (by simp)
    iapply (dec_AdminReply _ r)
    iframe HD
    iintro %w - -
    itrivial
  (try wp_auto)
  wp_for_post
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
