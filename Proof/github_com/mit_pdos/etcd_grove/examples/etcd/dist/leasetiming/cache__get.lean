/-
Lean-first (no Rocq counterpart).

The proof of `cache.get.spec` (`Spec/.../leasetiming/cache__get.lean`; `notes/lease-timing-scw-proof.md`, Phase 5,
"Session 12"): the key's entry (`entryOf`, `entryOf_res`); the condition `e.owned && time.Now().Before(e.deadline)`
proved once (`wp_bind`), its result telling, when true, the cached read's output fired: the clock read's update is
`cachedRead_readAU` (S3's drift from the entry's anchor, the deadline's `deadlineOk`), whose wand `Before` true
discharges. Otherwise the entry is dropped and the acquisition runs: `t0 := time.Now()` (its reading kept as the new
anchor, `readAU_reading`), `Grant` (`grantPromise.law` at `oτ = some τ0`: the promise `validUntil Γ L 0 (promiseUntil
τ0 ttl)`, the revoke right, `grantedOnce`), then the Txn `aTxn` (`CacheTxn.lean`) at the leased arm of `Commit`
(`commitLeased.law`, from `txn.Commit.spec`: its success names live leases), its update `ltNode_acqAu`. Refused, the read output at `k`'s value
(`aTxn_else`); applied, `k`'s value (`aTxn_then`), R2's element (the lease live: `PathsLeaseOk`), and the deadline
`guaranteed(t0, TTL)`, covered by the promise from `t0`'s anchor (`deadlineOk_grant`). An error of `Grant` or `Commit`
answers the unknown output.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__get
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.own
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.rangeVal
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Else
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.WithLease
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.time.NowAtomic
public import Perennial.Spec.time.Time__Before
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheRead
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CommitLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeRight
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

section pure
variable [GooseExts]

/-- `Before` true of two monotonic readings: the first's is the smaller. -/
theorem before_mono_lt {t d : time.Time} (ht : t.hasMono = true) (hd : d.hasMono = true)
    (h : time.Time.before t d = true) : sint.Z t.ext' < sint.Z d.ext' := by
  unfold time.Time.before at h
  rw [ht, hd] at h
  simpa using h

end pure

/-- The acquisition (`get` past its condition, the entry dropped): `t0`, `Grant`, the Txn, the new entry. A
macro, run at both places the condition is false (hygiene off: it names the proof's hypotheses). -/
syntax "lt_get_acq" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| lt_get_acq) => `(tactic| (
      imod machineClockLb_min with #Hmclk
      (try wp_auto)
      wp_apply (wp_Now clockMinReading (fun τ' mono => iprop(True ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
        as %t0 ⟨%mono0, %s', %τ0, ⟨-, #Hbr0, #Hrt0⟩, #Hmlb0, -, #Hs', %Hext0, %sec0, %Hwin0, %Hwall0, %HS0, %-⟩
      · iframe #
        iapply Clock.readAU_reading
        iapply (Clock.readAU_true (GF := GF))
      icombine Hs' Hs0 gives %Hss0
      have hs' : 0 ≤ sint.Z s' := by first | (rw [Hss0]; exact hs0) | (rw [← Hss0]; exact hs0)
      ihave #Hanc0 : cacheAnchor (GF := GF) ⟨mono0, τ0, s'⟩ $$ []
      · iunfold cacheAnchor
        iframe #
      -- `Grant`
      wp_apply (wp_ctx hAs) as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce, -⟩
      (try wp_auto)
      rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Grant_unfold.method_unfold]
      wp_pures
      wp_auto
      ihave #Hrto : realTimeLbO (GF := GF) (some τ0) $$ []
      · iunfold realTimeLbO
        iexact Hrt0
      wp_apply (wp_Grant cli lp eps V Γ (fun _ => True) gctx gcd x.TTL' (some τ0) hlm hauth hinj
        (fun h => by rw [hcapF] at h; cases h))
        $$ [Hlt] as %gresp %gerr ⟨Hlt, Hg⟩
      · iframe Hlt
        iframe #
      (try wp_auto)
      wp_apply Hgcancel
      icases Hg with (⟨%Hgerr, %m, #Hid, #Httl, %Hid0, -, Hvu, Htok, Hgo⟩ | %Hgfail)
      rotate_left
      · obtain ⟨Hgne, -⟩ := Hgfail
        cases gerr with
        | nil => exact absurd rfl Hgne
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
      subst Hgerr
      ihave #Hvu := Hvu $$ %τ0 %rfl
      -- the acquisition's Txn
      wp_auto
      wp_apply (wp_ctx hAs) as %tctx %tcd %tcancel ⟨#Htcancel, #Htctx, #Htce, -⟩
      (try wp_auto)
      -- `Else(OpGet(k))`
      wp_apply (wp_OpGet x.Key' slice.nil []) as %op3 #Hop3
      · iframe #
        ipureintro; exact concurrency.keyOp_not_panics
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      ipersist Hesl
      ihave #Heops := ltOpsAt_one (GF := GF) _ op3 (opGetModel x.Key' []) $$ [Hesl Hop3]
      · iframe #
      (try wp_auto)
      -- `Then(OpPut(own(k), "", WithLease(g.ID)), OpGet(k))`
      wp_apply wp_own
      (try wp_auto)
      wp_apply (wp_WithLease m.id) as %f #Hf
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %osl ⟨Hosl, -⟩
      ipersist Hosl
      ihave #Hopts := ltOptsAt_one (GF := GF) _ f (withLeaseM m.id) $$ [Hosl Hf]
      · iframe #
      (try wp_auto)
      wp_apply (wp_OpPut (x.Key' ++ go!"/own") go!"" _ [withLeaseM m.id]) as %op1 #Hop1
      · iframe #
        ipureintro; exact ltNot_leasePutPanics _ _
      (try wp_auto)
      wp_apply (wp_OpGet x.Key' slice.nil []) as %op2 #Hop2
      · iframe #
        ipureintro; exact concurrency.keyOp_not_panics
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %tsl ⟨Htsl, -⟩
      ipersist Htsl
      ihave #Htops := ltOpsAt_two (GF := GF) _
          ([op1, zero_val go_etcd_io.etcd.client.v3.Op].set (sint.nat (W64 (0 + 1))) op2) op1 op2
          (opPutModel (x.Key' ++ go!"/own") go!"" [withLeaseM m.id]) (opGetModel x.Key' []) rfl
        $$ [Htsl Hop1 Hop2]
      · iframe #
      (try wp_auto)
      -- `If(Compare(CreateRevision(own(k)), "=", 0))`
      wp_apply wp_own
      (try wp_auto)
      wp_apply (wp_CreateRevision (x.Key' ++ go!"/own")) as %c0 #Hc0
      (try wp_auto)
      wp_apply (wp_Compare c0 _ go!"=" .eq _ (.num (W64 0))) as %cc #Hcc
      · iframe #
        ipureintro
        exact ⟨by unfold cmpOpOf; simp, W64 0, Or.inr rfl, rfl⟩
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
      wp_apply (wp_Txn api addrs tctx tcd) as %tv ⟨%tp, %Htv, Hobj, #Hkt⟩
      · iframe #
      subst Htv
      (try wp_auto)
      wp_apply (wp_If tp addrs tctx tcd TxnBuild.empty _ _) $$ [Hobj] as Hobj
      · iframe #
        iframe Hobj
        ipureintro; exact ⟨rfl, rfl, rfl⟩
      (try wp_auto)
      wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp _ tctx tcd _ _ _
          [.put (x.Key' ++ go!"/own") go!"" m.id, .get (opGetModel x.Key' [])]) $$ [Hobj] as Hobj
      · iframe #
        iframe Hobj
        ipureintro
        exact ⟨by simp [ltTxnOpOf_leasePut, keyGet_txnOpOf], rfl, rfl⟩
      (try wp_auto)
      wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp _ tctx tcd _ _ _
          [.get (opGetModel x.Key' [])]) $$ [Hobj] as Hobj
      · iframe #
        iframe Hobj
        ipureintro
        exact ⟨by simp [keyGet_txnOpOf], rfl⟩
      ihave Hobj : txnObjAt (GF := GF) tp addrs tctx tcd ⟨aTxn x.Key' m.id, true, true, true⟩ $$ [Hobj]
      · iExactEq Hobj
        simp [TxnModel.empty, aTxn, compareM, cmpKeyM]
      (try wp_auto)
      obtain ⟨hp, hin', hro, hpl⟩ := aTxn_ok x.Key' m.id
      have hsz := aTxn_size x.Key' m.id (ltRegKeys_length hin.1)
      ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
      ihave Hau := ltNode_acqAu γ γn Γ x hk0 hin m.id Hid0 go!"" (txnWireOf (aTxn x.Key' m.id))
        (by rw [aTxn_wire]; exact ⟨_, rfl⟩) (by rw [aTxn_wire]; exact ⟨_, rfl⟩)
        (fun σ h => aTxn_guard σ x.Key' m.id h) Ψ $$ Hinv HL Hgo
      wp_apply (commitLeased_law_holds wp_Commit tp addrs api Γ.kv tctx tcd ⟨aTxn x.Key' m.id, true, true, true⟩
          (fun σ => iprop(Ψ (acqOut (txn.txnOk σ.kvs (txnWireOf (aTxn x.Key' m.id))) (kvVal σ x.Key')) ∗
            (⌜txn.txnOk σ.kvs (txnWireOf (aTxn x.Key' m.id)) = true ∧ m.id ∈ σ.leases.ids⌝ -∗
              m.id ↪[γn.o] (some (x.Key', kvVal σ x.Key') : Option (GoString × GoString))))))
        $$ [Hlt Hobj Hau] as %resp %err ⟨Hlt, Hout⟩
      · iframe Hlt Hobj
        iframe #
        isplitl []
        · ipureintro; exact txnCommitPre_of_plain _ hp hin'
        isplitl []
        · ipureintro; exact ⟨hro, hlm, hpl⟩
        isplitl [Hau]
        · iexact Hau
        · ipureintro; exact hsz
      (try wp_auto)
      wp_apply Htcancel
      icases Hout with (⟨%Herr, %mr, %σ, #Hmr, HQ, %Hσ⟩ | %Herr)
      rotate_left
      · ----------------------------------------------------------------------------------------------
        -- an error: the unknown output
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
      obtain ⟨hok, hrel, hlease⟩ := Hσ
      icases HQ with ⟨HΨo, Hel⟩
      ihave #Hmr' := Hmr
      iunfold txnRespMsg at Hmr'
      icases Hmr' with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
      wp_auto
      have hok' : mr.succeeded = txn.txnOk σ.kvs (txnWireOf (aTxn x.Key' m.id)) := hok
      cases hs : mr.succeeded
      · ----------------------------------------------------------------------------------------------
        -- refused: the read output at `k`'s value
        rw [hs] at hok' hrel
        have hel := aTxn_else σ x.Key' m.id _ mr.resps hok'.symm hrel
        wp_auto
        wp_apply (wp_rangeVal resp mr (W64 0) (by decide) hel.1)
        · iframe #
        (try wp_auto)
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
        · ileft
          iExactEq HΨo
          rw [← hok']
          rw [hel.2]
          rfl
      · ----------------------------------------------------------------------------------------------
        -- applied: the entry owned, R2's element, the new deadline
        rw [hs] at hok' hrel hlease
        have hthen := aTxn_then σ x.Key' m.id _ mr.resps hin.1 hok'.symm hrel
        have hlive : m.id ∈ σ.leases.ids := by
          rw [aTxn_wire] at hlease
          have hl : m.id = W64 0 ∨ m.id ∈ σ.leases.ids := by
            simp only [TxnModel.branch, ↓reduceIte, txn.PathsLeaseOk, txn.PathLeaseOk] at hlease
            first | exact hlease.1 | exact hlease | simpa using hlease
          rcases hl with h | h
          · exact absurd h Hid0
          · exact h
        have hcl : txn.txnOk σ.kvs (txnWireOf (aTxn x.Key' m.id)) = true ∧ m.id ∈ σ.leases.ids :=
          ⟨hok'.symm, hlive⟩
        ihave Hel := Hel $$ %hcl
        wp_auto
        wp_apply (wp_rangeVal resp mr (W64 1) (by decide) hthen.1)
        · iframe #
        (try wp_auto)
        wp_apply (wp_guaranteed t0 m.ttl) as %d %ok %Hgd
        (try wp_auto)
        have h1 : sint.nat (W64 1) = 1 := rfl
        try simp only [h1]
        try simp only [hthen.2]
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
          cases hokd : ok
          · simp
            itrivial
          · simp only [↓reduceIte]
            iunfold ownedRes
            try simp only
            iframe Htok Hel
            iexists promiseUntil (τ0 : Rat) m.ttl, ⟨mono0, τ0, s'⟩
            iframe #
            ipureintro
            obtain ⟨hwin, hlim, hmpos, hmlt⟩ := HS0 hS3
            have htm : t0.hasMono = true := Hwin0 (by intro h; rw [h] at hmpos; simp at hmpos) hwin
            have hrange := (Hgd.1.1 hokd)
            have hsub : sint.Z t0.ext' = sint.Z mono0 - sint.Z s' := by
              rw [Hext0 htm]; exact Clock.sint_sub_pos hmpos hs'
            have hw := Hwall0 htm
            unfold wallLimitSec at hlim
            obtain ⟨hdm, hde⟩ := Hgd.2.2 hokd htm (by omega) (by omega)
            exact deadlineOk_grant (a := ⟨mono0, τ0, s'⟩) hdm
              (by show sint.Z d.ext' + sint.Z s' - sint.Z mono0 = _; omega) (by omega)
        · ileft
          iExactEq HΨo
          rw [← hok']
          rfl))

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

set_option maxHeartbeats 6400000 in
theorem cache.get.wp_proof
    (wp_entryOf : cache.entryOf.spec (GF := GF) (hG := hG))
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_own : own.spec (GF := GF) (hG := hG))
    (wp_rangeVal : rangeVal.spec (GF := GF) (hG := hG))
    (wp_guaranteed : guaranteed.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Compare : Compare.spec (GF := GF) (hG := hG))
    (wp_CreateRevision : CreateRevision.spec (GF := GF) (hG := hG))
    (wp_WithLease : WithLease.spec (GF := GF) (hG := hG))
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_OpGet : OpGet.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_Grant : grantPromise.law (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) :
    cache.get.spec (GF := GF) (hG := hG) := by
  intro π γ c Γ x Ψ hvok hS3 hk0
  obtain ⟨hauth, hlm, hinj, hAs, hcapF⟩ := hvok
  wp_start as ⟨Hlt, Hc, Hupd, #Htie⟩
  iunfold cacheRes at Hc
  icases Hc with ⟨%γn, %cli, %mref, %ents, %lp, %eps, %V, #Hinv, #Hcli, #Hents, Hm, Hall, #Hlc, #Hcl⟩
  iunfold ltUpd at Hupd
  icases Hupd with ⟨%hin, Hupd⟩
  simp only [ltIsWrite, hk0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  icases Hupd with #HL
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave ⟨%s0, %mono00, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Ptime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
  -- the clients
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  ihave #Hcl' := Hcl
  iunfold ltClient at Hcl'
  icases Hcl' with ⟨#Hnc, #Hnp, #Hmem⟩
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cli eps V Γ $$ [Hnc Hnp Hmem]
  · iframe #
  ihave #Hkv := isKv_of_kvClientAt cli api eps V Γ hauth $$ Hkc
  ihave #HkvL := isKvL_of_kvClientAt cli api eps V Γ hauth $$ Hkc
  ihave #Hkv' := Hkv
  iunfold isKv at Hkv'
  icases Hkv' with ⟨%addrs, #Hko, -, -⟩
  ihave #Hkc' := Hkc
  iunfold kvClientAt at Hkc'
  icases Hkc' with ⟨-, -, #Hkvf, -⟩
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Hlr := kvLeaseRight_of_ltNode γ γn Γ $$ Hinv
  wp_auto
  wp_apply (wp_entryOf c mref ents x.Key') $$ [Hm] as %e He
  · iframe Hm
    iframe #
  ihave ⟨%ents', Hm, He, Hback⟩ := entryOf_res γn Γ mref ents x.Key' e $$ [He Hall]
  · iframe He Hall
  iunfold entryRes at He
  icases He with ⟨%v, He, Hown⟩
  wp_auto
  ------------------------------------------------------------------------------------------------
  -- the condition `e.owned && time.Now().Before(e.deadline)`
  cases hv : v.owned'
  · -- not owned: the acquisition
    wp_auto
    lt_get_acq
  · ihave OHown : ownedRes γn Γ x.Key' v.lease' v.val' v.deadline' $$ [Hown]
    · iExactEq Hown
      simp
    iunfold ownedRes at OHown
    icases OHown with ⟨OHtok, OHel, %X, %a, #OHvu, #OHanc, %Hdl⟩
    ihave #OHanc' := OHanc
    iunfold cacheAnchor at OHanc'
    icases OHanc' with ⟨#OHlba, #OHrta, #OHsa, #OHba⟩
    icombine OHsa Hs0 gives %Hss
    ihave #OHvuK : validUntilK Γ.kv v.lease' X $$ [OHvu]
    · iunfold validUntil at OHvu
      iexact OHvu
    ihave OHau := cachedRead_readAU γ γn Γ x hk0 hin v.lease' v.val' X a v.deadline' hS3 Hdl Ψ
      $$ Hinv Htie HL OHel OHvuK OHanc
    wp_auto
    wp_apply (wp_Now a.mono (fun _ mono => iprop(v.lease' ↪[γn.o]
        (some (x.Key', v.val') : Option (GoString × GoString)) ∗
        (⌜sint.Z mono < sint.Z v.deadline'.ext' + sint.Z a.s⌝ -∗ Ψ (cachedOut v.val'))))) $$ [OHau]
      as %t ⟨%mono, %s, %τ', ⟨OHel, OHΨ⟩, -, %Hr, #OHs, %Hext, %sec, %Hwin, -, %HS, %-⟩
    · iframe #
      try dsimp only
      iexact OHau
    icombine OHs Hs0 gives %Hss'
    wp_apply (wp_Before t v.deadline')
    cases hb : time.Time.before t v.deadline'
    · -- past the deadline: the acquisition
      wp_auto
      lt_get_acq
    · ----------------------------------------------------------------------------------------------
      -- the cached read
      have hlt' : sint.Z mono < sint.Z v.deadline'.ext' + sint.Z a.s := by
        obtain ⟨hwin, -, hmpos, -⟩ := HS hS3
        have htm : t.hasMono = true := Hwin (by intro h; rw [h] at hmpos; simp at hmpos) hwin
        have hlt := before_mono_lt htm Hdl.1 hb
        rw [Hext htm] at hlt
        subst Hss Hss'
        rw [Clock.sint_sub_pos hmpos hs0] at hlt
        omega
      ihave OHΨ := OHΨ $$ %hlt'
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hm Hback He OHtok OHel]
      · iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists v
        iframe He
        simp only [hv, ↓reduceIte]
        iunfold ownedRes
        iframe OHtok OHel
        iexists X, a
        iframe #
        ipureintro; exact Hdl
      · ileft
        iExactEq OHΨ
        rfl

end proof

end leasetiming
end EtcdGrove
end Perennial
