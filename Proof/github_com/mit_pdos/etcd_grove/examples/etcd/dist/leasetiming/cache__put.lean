/-
Lean-first (no Rocq counterpart).

The proof of `cache.put.spec` (`Spec/.../leasetiming/cache__put.lean`; `notes/lease-timing-scw-proof.md`, Phase 5,
"Session 10"): the key's entry (`entryOf`, `entryOf_res`); not owned, the zero output, the slot update fired at once
(`ltNode_fireKeep`, `baseStep_put_zero`); owned, the transaction `oTxn` (`If(LeaseValue(k/own) = L).Then(Put(k,
v)).Else(Get(k/own))`, `CacheTxn.lean`) at the plain write arm of `txn.Commit.spec`, its update `ltNode_ownPutAu`
(the entry's R2 element passed in and back). On an error, the entry is dropped (`owned := false`) and the output is
unknown. Applied, the entry's value is the new one and its element follows. Refused, the entry is dropped; if
`ownLost` says `k/own` is absent or at another lease (`oTxn_else`), R2's entry of `L` was in its expiry branch at the
transaction's state (`ltNode_ownPutAu`'s refusal fact), so real time had reached the entry's promise `X`
(`expiryEvK`, `validUntil`); the `time.Now()` after it reads at a real time past `X` (the read's update, under the
clock tie's mirror: `clockTieInv_lb`), and within S3's drift bound of the entry's anchor (`Clock.readingDrift`), so its
monotonic reading is not before the deadline (`deadlineOk_reach`): `Before` is false and the panic is not reached.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__put
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.own
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ownLost
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Else
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.LeaseValue
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.time.NowAtomic
public import Perennial.Spec.time.Time__Before
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie
public import GooseLang.Ext.Clock.ReadingDrift

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client Clock etcd_dist etcd_dist.view go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 3200000 in
theorem cache.put.wp_proof
    (wp_entryOf : cache.entryOf.spec (GF := GF) (hG := hG))
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_own : own.spec (GF := GF) (hG := hG))
    (wp_ownLost : ownLost.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG))
    (wp_Compare : Compare.spec (GF := GF) (hG := hG))
    (wp_LeaseValue : LeaseValue.spec (GF := GF) (hG := hG))
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_OpGet : OpGet.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG)) :
    cache.put.spec (GF := GF) (hG := hG) := by
  intro π γ c Γ x Ψ hvok hS3 hk1
  obtain ⟨hauth, -, -, hAs, -⟩ := hvok
  wp_start as ⟨Hlt, Hc, Hupd, #Htie⟩
  iunfold cacheRes at Hc
  icases Hc with ⟨%γn, %cli, %mref, %ents, %lp, %eps, %V, #Hinv, #Hcli, #Hents, Hm, Hall, #Hlc, #Hcl⟩
  iunfold ltUpd at Hupd
  icases Hupd with ⟨%hin, Hupd⟩
  have hk0' : x.Kind' ≠ W64 0 := by rw [hk1]; decide
  simp only [ltIsWrite, hk0', decide_false, Bool.not_false, ↓reduceIte]
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- the KV client
  ihave #Hcl' := Hcl
  iunfold ltClient at Hcl'
  icases Hcl' with ⟨#Hnc, #Hnp, #Hmem⟩
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cli eps V Γ $$ [Hnc Hnp Hmem]
  · iframe #
  ihave #Hkv := isKv_of_kvClientAt cli api eps V Γ hauth $$ Hkc
  ihave #Hkv' := Hkv
  iunfold isKv at Hkv'
  icases Hkv' with ⟨%addrs, #Hko, -, -⟩
  ihave #Hkc' := Hkc
  iunfold kvClientAt at Hkc'
  icases Hkc' with ⟨-, -, #Hkvf, -⟩
  ihave #Hnil := optsAt_nil (GF := GF)
  wp_auto
  wp_apply (wp_entryOf c mref ents x.Key') $$ [Hm] as %e He
  · iframe Hm
    iframe #
  ihave ⟨%ents', Hm, He, Hback⟩ := entryOf_res γn Γ mref ents x.Key' e $$ [He Hall]
  · iframe He Hall
  iunfold entryRes at He
  icases He with ⟨%v, He, Hown⟩
  wp_auto
  cases hv : v.owned'
  · ------------------------------------------------------------------------------------------------
    -- not owned: the zero output, the slot update fired at once
    iapply fupd_wp
    imod ltNode_fireKeep γ γn Γ x (zero_val Output) Ψ (fun st => baseStep_put_zero st x hk1) $$ Hinv Hupd
      with HΦo
    imodintro
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hm Hback He Hown]
    · iunfold cacheRes
      iexists γn, cli, mref, ents', lp, eps, V
      iframe Hm
      iframe #
      iapply Hback
      iunfold entryRes
      iexists v
      iframe He
      rw [hv]
      iexact Hown
    · ileft
      iexact HΦo
  · ------------------------------------------------------------------------------------------------
    -- owned: the guarded transaction
    ihave Hown : ownedRes γn Γ x.Key' v.lease' v.val' v.deadline' $$ [Hown]
    · iExactEq Hown
      simp
    iunfold ownedRes at Hown
    icases Hown with ⟨Htok, Hel, %X, %a, #Hvu, #Hanc, %Hdl⟩
    ihave Hau := ltNode_ownPutAu γ γn Γ x hk1 hin v.lease' v.val' (txnWireOf (oTxn x.Key' x.Val' v.lease'))
      (by rw [oTxn_wire]) (by rw [oTxn_wire]; exact ⟨_, rfl⟩)
      (fun σ h => oTxn_guard σ x.Key' x.Val' v.lease' h) Ψ $$ Hinv Hupd Hel
    wp_apply (wp_ctx hAs) as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
    (try wp_auto)
    -- `Else(OpGet(own(k)))`'s operation
    wp_apply wp_own
    (try wp_auto)
    wp_apply (wp_OpGet (x.Key' ++ go!"/own") slice.nil []) as %op2 #Hop2
    · iframe #
      ipureintro; exact concurrency.keyOp_not_panics
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %esl ⟨Hesl, -⟩
    ipersist Hesl
    ihave #Heops := ltOpsAt_one (GF := GF) _ op2 (opGetModel (x.Key' ++ go!"/own") []) $$ [Hesl Hop2]
    · iframe #
    (try wp_auto)
    -- `Then(OpPut(k, v))`'s operation
    wp_apply (wp_OpPut x.Key' x.Val' slice.nil []) as %op1 #Hop1
    · iframe #
      ipureintro; exact ltNot_putPanics _ _
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %tsl ⟨Htsl, -⟩
    ipersist Htsl
    ihave #Htops := ltOpsAt_one (GF := GF) _ op1 (opPutModel x.Key' x.Val' []) $$ [Htsl Hop1]
    · iframe #
    (try wp_auto)
    -- `If(Compare(LeaseValue(own(k)), "=", L))`'s comparison
    wp_apply wp_own
    (try wp_auto)
    wp_apply (wp_LeaseValue (x.Key' ++ go!"/own")) as %c0 #Hc0
    (try wp_auto)
    wp_apply (wp_Compare c0 _ go!"=" .eq _ (.num v.lease')) as %cc #Hcc
    · iframe #
      ipureintro
      exact ⟨by unfold cmpOpOf; simp, v.lease', Or.inr (Or.inr rfl), rfl⟩
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    ipersist Hcsl
    ihave #Hcmps := ltCmpsAt_one (GF := GF) _ cc _ $$ [Hcsl Hcc]
    · iframe #
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Txn_unfold.method_unfold]
    wp_pures
    wp_auto
    wp_apply (wp_Txn api addrs pctx pcd) as %tv ⟨%tp, %Htv, Hobj, #Hkt⟩
    · iframe #
    subst Htv
    (try wp_auto)
    wp_apply (wp_If tp addrs pctx pcd TxnBuild.empty _ _) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    (try wp_auto)
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp _ pctx pcd _ _ _ [.put x.Key' x.Val' (W64 0)])
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro
      exact ⟨by simp [ltTxnOpOf_put], rfl, rfl⟩
    (try wp_auto)
    wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp _ pctx pcd _ _ _
        [.get (opGetModel (x.Key' ++ go!"/own") [])]) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro
      exact ⟨by simp [keyGet_txnOpOf], rfl⟩
    ihave Hobj : txnObjAt (GF := GF) tp addrs pctx pcd ⟨oTxn x.Key' x.Val' v.lease', true, true, true⟩ $$ [Hobj]
    · iExactEq Hobj
      simp [TxnModel.empty, oTxn, compareM, cmpKeyM]
    (try wp_auto)
    obtain ⟨hp, hin', hro, hpk⟩ := oTxn_ok x.Key' x.Val' v.lease'
    have hsz := oTxn_size x.Key' x.Val' v.lease' (ltRegKeys_length hin.1) hin.2
    ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
    wp_apply (wp_Commit tp addrs api Γ.kv none false pctx pcd ⟨oTxn x.Key' x.Val' v.lease', true, true, true⟩
        (fun σ => iprop(Ψ (putOut (txn.txnOk σ.kvs (txnWireOf (oTxn x.Key' x.Val' v.lease')))) ∗
          v.lease' ↪[γn.o] (some (x.Key', cond (txn.txnOk σ.kvs (txnWireOf (oTxn x.Key' x.Val' v.lease')))
            x.Val' v.val') : Option (GoString × GoString)) ∗
          (⌜txn.txnOk σ.kvs (txnWireOf (oTxn x.Key' x.Val' v.lease')) = false⌝ -∗
            ⌜∃ kv, kvAt σ (x.Key' ++ go!"/own") = some kv ∧ kv.lease = v.lease'⌝ ∨ expiryEvK Γ.kv v.lease'))))
      $$ [Hlt Hobj Hau] as %resp %err ⟨Hlt, Hout⟩
    · iframe Hlt Hobj
      iframe #
      isplitl []
      · ipureintro; exact txnCommitPre_of_plain _ hp hin'
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [Hau]; rotate_left
      · ipureintro; exact hsz
      simp only [intuitionisticallyIf]
      iright; iright; iright; ileft
      isplitl []
      · ipureintro; exact ⟨hro, hpk⟩
      iexact Hau
    (try wp_auto)
    wp_apply Hpcancel
    icases Hout with (⟨%Herr, %mr, %σ, #Hmr, HQ, %Hσ, -⟩ | ⟨%Herr, -, -⟩)
    rotate_left
    · ----------------------------------------------------------------------------------------------
      -- an error: the entry dropped, the unknown output
      obtain ⟨Hne, -⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hm Hback He]
      · iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists _
        iframe He
        simp
        itrivial
      · iright; ipureintro; rfl
    subst Herr
    obtain ⟨hok, hrel, -⟩ := Hσ
    simp only [hro, Bool.false_eq_true, ↓reduceIte]
    icases HQ with ⟨HΦp, Hel, Hev⟩
    ihave #Hmr' := Hmr
    iunfold txnRespMsg at Hmr'
    icases Hmr' with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
    wp_auto
    have hok' : mr.succeeded = txn.txnOk σ.kvs (txnWireOf (oTxn x.Key' x.Val' v.lease')) := hok
    cases hs : mr.succeeded
    · ----------------------------------------------------------------------------------------------
      -- refused: the entry dropped; `ownLost` before the deadline is refuted
      rw [hs] at hok' hrel
      have hel := oTxn_else σ x.Key' x.Val' v.lease' _ mr.resps hok'.symm hrel
      rw [← hok']
      wp_auto
      wp_apply (wp_ownLost resp mr v.lease' hel.1)
      · iframe #
      cases hol : ownLostOf mr.resps v.lease'
      · wp_auto
        ihave Hall' := Hback $$ [He]
        · iunfold entryRes
          iexists _
          iframe He
          simp
          itrivial
        iapply HΦ
        iframe Hlt
        isplitl [Hm Hall']
        · iunfold cacheRes
          iexists γn, cli, mref, ents', lp, eps, V
          iframe Hm Hall'
          iframe #
        · ileft
          iExactEq HΦp
          rfl
      · ihave Hev := Hev $$ %rfl
        icases Hev with (%Hown' | #Hexp)
        · exact absurd Hown' (hel.2 hol)
        iunfold validUntil at Hvu
        iunfold expiryEvK at Hexp
        ihave #HX := Hexp $$ %(lease.xS3.intro hS3) %X Hvu
        iunfold cacheAnchor at Hanc
        icases Hanc with ⟨#Hlba, #Hrta, #Hsa, #Hba⟩
        ihave ⟨%s0, %mono0, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Ptime
        have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
        icombine Hsa Hs0 gives %Hss
        wp_auto
        wp_apply (wp_Now a.mono (fun τ' mono => iprop((⌜X ≤ (τ' : Rat)⌝ ∗ ⌜a.τ ≤ τ'⌝) ∗
            Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
          as %t ⟨%mono, %s, %τ', ⟨⟨%hX, %hτ⟩, #Hbr, -⟩, -, %Hr, #Hs, %Hext, %sec, %Hwin, -, %HS, %-⟩
        · iframe #
          iapply Clock.readAU_reading
          iunfold Clock.readAU
          iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hmh Ho
          imod (clockTieInv_lb Γ.kv ⊤ (fun _ _ => CoPset.mem_full) τ' X) $$ Htie Ho HX with ⟨Ho, %h1⟩
          ihave ⟨⟨Ho, -⟩, %h2⟩ := persistent_entails_left (realTimeLb_valid τ' a.τ) $$ [Ho]
          · iframe Ho Hrta
          imodintro
          iframe Ho
          ipureintro
          exact ⟨h1, h2⟩
        icombine Hs Hs0 gives %Hss'
        ihave %Hpair := Clock.readingDrift (a.mono, a.τ) (mono, τ') $$ [Hba Hbr]
        · iframe Hba Hbr
        have hbf : time.Time.before t v.deadline' = false := by
          obtain ⟨hwin, -, hmpos, -⟩ := HS hS3
          have htm : t.hasMono = true := Hwin (by intro h; rw [h] at hmpos; simp at hmpos) hwin
          have hdm : v.deadline'.hasMono = true := Hdl.1
          unfold time.Time.before
          rw [htm, hdm]
          simp only [Bool.and_self, ↓reduceIte, decide_eq_false_iff_not]
          intro hlt
          rw [Hext htm] at hlt
          subst Hss Hss'
          rw [Clock.sint_sub_pos hmpos hs0] at hlt
          have hdr : driftOk (a.mono, a.τ) (mono, τ') := driftOk_of_pair hτ (Hpair hS3)
          have := deadlineOk_reach Hdl hdr (by omega)
          exact absurd hX (Rat.not_le.2 this)
        wp_apply (wp_Before t v.deadline')
        rw [hbf]
        wp_auto
        ihave Hall' := Hback $$ [He]
        · iunfold entryRes
          iexists _
          iframe He
          simp
          itrivial
        iapply HΦ
        iframe Hlt
        isplitl [Hm Hall']
        · iunfold cacheRes
          iexists γn, cli, mref, ents', lp, eps, V
          iframe Hm Hall'
          iframe #
        · ileft
          iExactEq HΦp
          rfl
    · ----------------------------------------------------------------------------------------------
      -- applied: the entry's value is the new one, its element follows
      rw [hs] at hok'
      rw [← hok']
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hm Hback He Htok Hel]
      · iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists _
        iframe He
        simp only [hv, ↓reduceIte]
        iunfold ownedRes
        iframe Htok
        isplitl [Hel]
        · iExactEq Hel
          simp
        iexists X, a
        iframe #
        ipureintro; exact Hdl
      · ileft
        iExactEq HΦp
        rfl

end proof

end leasetiming
end EtcdGrove
end Perennial
