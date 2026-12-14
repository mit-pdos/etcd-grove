/-
Lean-first (no Rocq counterpart).

The proof of `cache.renew.spec` (`Spec/.../leasetiming/cache__renew.lean`; `notes/lease-timing-scw-proof.md`, Phase 5,
"Session 13"): the key's entry (`entryOf`, `entryOf_res`); not owned, the zero output. Owned: `t0 := time.Now()` (its
reading kept as a new anchor, `readAU_reading`), then `KeepAliveOnce` at `keepAliveOnce.law` (`τ0`, the entry's grant
`0`). No reply: the entry dropped, the unknown output. A reply of TTL `≤ 0`: the entry dropped; the entry's revoke right
and `grantEnded` say its promise `X` has passed (`realTimeLb n`, `X ≤ n`), so the `time.Now()` after it reads at a
real time `τ' ≥ n`, within S3's drift bound of the entry's anchor (`Clock.readingDrift`), and `deadlineOk_reach` makes
`Before` false: the panic is not reached. A reply of TTL `> 0`: the new promise `validUntil Γ L g' (promiseUntil τ0
t)` is the entry's grant's (`validUntil` is per id); `guaranteed(t0, t)` not `ok` drops the entry; else `After`
decides: the new deadline with the new promise and anchor (`deadlineOk_grant`), or the entry kept as it was.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__renew
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Spec.time.NowAtomic
public import Spec.time.Time__After
public import Perennial.Spec.time.Time__Before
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

/-- (Session 59) **An owned entry's lease has its grant seen committed**: the node invariant's `ltOwnEnt` keeps the
lease's `grantedOnce` (`grantedOnceK`), whose persistent half is `grantSeenK` (`grantSeenK_of_grantedOnce`). -/
theorem ltOwn_grantSeen (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (L : w64) (kv : GoString × GoString)
    (E : CoPset) (hE : (↑ltNodeN : CoPset) ⊆ E) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ L ↪[γn.o] (some kv : Option (GoString × GoString)) ={E}=∗
      L ↪[γn.o] (some kv : Option (GoString × GoString)) ∗ grantSeenK Γ.kv L := by
  have := hE
  iintro #Hinv Hel
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  iunfold ltOwn at Ho
  icases Ho with ⟨%M, Ha, Hm⟩
  ihave %hM := ghost_map_lookup $$ Ha Hel
  icases (BigSepM.bigSepM_lookup_acc hM).1 $$ Hm with ⟨Hent, Hback⟩
  iunfold ltOwnEnt at Hent
  icases Hent with ⟨Hg, Hob⟩
  iunfold grantedOnce at Hg
  icases Hg with ⟨%γt, #Hgel, Htk⟩
  imod Hclose $$ [Hσ Hb Ha Htk Hob Hback] with -
  · inext
    unfold ltNodeBody
    iexists σ, st
    iframe Hσ Hb
    isplitr
    · ipureintro; exact Ht
    · unfold ltOwn
      iexists M
      iframe Ha
      iapply Hback
      unfold ltOwnEnt grantedOnce
      iframe Hob
      iexists γt
      iframe Htk Hgel
  imodintro
  iframe Hel
  unfold grantSeenK
  iexists γt
  iexact Hgel

/-- (Session 59) `clockTieInv_lower` restated at `hG` (as `clockTieX_raiseH`), so that its update eliminates at a
weakest precondition over `hG`. -/
theorem clockTieInv_lowerH (γk : KVNames) (E : CoPset) (hE : (↑clockTieN : CoPset) ⊆ E) (X : Rat) :
    ⊢ clockTieInv (Gg := hG.goose_globalGS) γk -∗ realTimeLbK γk X -∗
      |={E}=> ∃ n : Nat, realTimeLb (G := hG.goose_globalGS) n ∗ ⌜X ≤ (n : Rat)⌝ := by
  iintro #Hi #Hx
  imod (clockTieInv_lower (Gg := hG.goose_globalGS) γk E hE X) $$ Hi Hx with ⟨%n, #Hn, %hn⟩
  imodintro
  iexists n
  iframe Hn
  ipureintro; exact hn

set_option maxHeartbeats 3200000 in
theorem cache.renew.wp_proof
    (wp_entryOf : cache.entryOf.spec (GF := GF) (hG := hG))
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_guaranteed : guaranteed.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_After : EtcdGrove.time.Time.After.spec (GF := GF) (hG := hG))
    (wp_KeepAliveOnce : keepAliveOnce.law (GF := GF) (hG := hG)) :
    cache.renew.spec (GF := GF) (hG := hG) := by
  intro π γ c Γ x hvok hS3
  obtain ⟨hauth, hlm, hinj, hAs, -⟩ := hvok
  wp_start as ⟨Hlt, Hc, #Htie⟩
  iunfold cacheRes at Hc
  icases Hc with ⟨%γn, %cli, %mref, %ents, %lp, %eps, %V, #Hinv, #Hcli, #Hents, Hm, Hall, #Hlc, #Hcl⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave ⟨%s0, %mono00, #Hs0, -, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Ptime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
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
    -- not owned: the zero output
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl; rotate_left
    · ipureintro; rfl
    iunfold cacheRes
    iexists γn, cli, mref, ents', lp, eps, V
    iframe Hm
    iframe #
    iapply Hback
    iunfold entryRes
    iexists v
    iframe He
    rw [hv]
    iexact Hown
  · ------------------------------------------------------------------------------------------------
    -- owned: `t0`, then `KeepAliveOnce`
    ihave Hown : ownedRes γn Γ x.Key' v.lease' v.val' v.deadline' $$ [Hown]
    · iExactEq Hown
      simp
    iunfold ownedRes at Hown
    icases Hown with ⟨Htok, Hel, %X, %a, #Hvu, #Hanc, %Hdl⟩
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
    wp_apply (wp_ctx hAs) as %kctx %kcd %kcancel ⟨#Hkcancel, #Hkctx, #Hkce, #Hkic⟩
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_KeepAliveOnce_unfold.method_unfold]
    wp_pures
    wp_auto
    -- (Session 59) the law's grant witness, from the node invariant; `io.EOF`'s status fact, from `io`'s init
    imod (ltOwn_grantSeen γ γn Γ v.lease' (x.Key', v.val') ⊤ (fun _ _ => CoPset.mem_full)) $$ Hinv Hel
      with ⟨Hel, #Hgs⟩
    ihave #Heof : client.eofOk (GF := GF) $$ []
    · iapply (client.eofOk_of_init hAs)
      iPkgInit
    wp_apply (wp_KeepAliveOnce cli lp eps V Γ (fun _ => True) kctx kcd v.lease' 0 τ0 hlm hauth hinj hS3)
      $$ [Hlt] as %resp %err ⟨Hlt, Hk⟩
    · iframe Hlt
      iframe #
    (try wp_auto)
    wp_apply Hkcancel
    icases Hk with (⟨%Hrnn, %t, #Httl, Hk⟩ | %Hkfail)
    rotate_left
    · ----------------------------------------------------------------------------------------------
      -- no reply: the entry dropped, the unknown output
      obtain ⟨Hne, Hrn⟩ := Hkfail
      subst Hrn
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl; rotate_left
      · ipureintro; rfl
      iunfold cacheRes
      iexists γn, cli, mref, ents', lp, eps, V
      iframe Hm
      iframe #
      iapply Hback
      iunfold entryRes
      iexists _
      iframe He
      simp
      itrivial
    icases Hk with (⟨%Hok, %g', #Hvu', -⟩ | ⟨%Hfail, Hend⟩)
    · ----------------------------------------------------------------------------------------------
      -- a TTL `t > 0`: the new promise
      obtain ⟨Herr, ht⟩ := Hok
      subst Herr
      have htn : decide (sint.Z t ≤ sint.Z (W64 0)) = false := by
        rw [decide_eq_false_iff_not]; have h0 : sint.Z (W64 0) = 0 := rfl; omega
      have hrn : decide (resp = null) = false := decide_eq_false Hrnn
      simp only [hrn, Bool.not_false]
      (try wp_auto)
      try simp only [htn]
      (try wp_auto)
      wp_apply (wp_guaranteed t0 t) as %dv %ok %Hgd
      (try wp_auto)
      cases hokd : ok
      · -- not `ok`: the entry dropped
        wp_auto
        iapply HΦ
        iframe Hlt
        isplitl; rotate_left
        · ipureintro; rfl
        iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists _
        iframe He
        simp
        itrivial
      wp_auto
      ihave #Hvu0 : validUntil (GF := GF) Γ v.lease' 0 (promiseUntil (τ0 : Rat) t) $$ [Hvu']
      · iunfold validUntil at Hvu'
        iunfold validUntil
        iexact Hvu'
      wp_apply (wp_After _ dv v.deadline' _) $$ [d] as %b d
      · iframe #
        iframe d
      cases b
      · -- the old deadline is the later: the entry kept
        wp_auto
        iapply HΦ
        iframe Hlt
        isplitl; rotate_left
        · ipureintro; rfl
        iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists _
        iframe He
        simp only [hv, ↓reduceIte]
        iunfold ownedRes
        iframe Htok Hel
        iexists X, a
        iframe #
        ipureintro; exact Hdl
      · -- the new deadline, with the new promise and anchor
        wp_auto
        iapply HΦ
        iframe Hlt
        isplitl; rotate_left
        · ipureintro; rfl
        iunfold cacheRes
        iexists γn, cli, mref, ents', lp, eps, V
        iframe Hm
        iframe #
        iapply Hback
        iunfold entryRes
        iexists _
        iframe He
        simp only [hv, ↓reduceIte]
        iunfold ownedRes
        try simp only
        iframe Htok Hel
        iexists promiseUntil (τ0 : Rat) t, ⟨mono0, τ0, s'⟩
        iframe #
        ipureintro
        obtain ⟨hwin, hlim, hmpos, hmlt⟩ := HS0 hS3
        have htm : t0.hasMono = true := Hwin0 (by intro h; rw [h] at hmpos; simp at hmpos) hwin
        have hsub : sint.Z t0.ext' = sint.Z mono0 - sint.Z s' := by
          rw [Hext0 htm]; exact Clock.sint_sub_pos hmpos hs'
        have hw := Hwall0 htm
        unfold wallLimitSec at hlim
        have hrange := (Hgd.1.1 hokd)
        obtain ⟨hdm, hde⟩ := Hgd.2.2 hokd htm (by omega) (by omega)
        exact deadlineOk_grant (a := ⟨mono0, τ0, s'⟩) hdm
          (by show sint.Z dv.ext' + sint.Z s' - sint.Z mono0 = _; omega) (by omega)
    · ----------------------------------------------------------------------------------------------
      -- a TTL `t ≤ 0`: the entry dropped; `Before` is false (the grant has ended)
      obtain ⟨Hne, ht⟩ := Hfail
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => ?_
      have htn : decide (sint.Z t ≤ sint.Z (W64 0)) = true := by
        rw [decide_eq_true_iff]; have h0 : sint.Z (W64 0) = 0 := rfl; omega
      -- (Session 59) the server's expiry evidence, at the KV level's real time, lowered by the clock tie
      ihave #Hev := Hend $$ Htok
      iunfold expiryEvK at Hev
      iunfold validUntil at Hvu
      ihave #HXk := Hev $$ %(lease.xS3.intro hS3) %X Hvu
      imod (clockTieInv_lowerH Γ.kv ⊤ (fun _ _ => CoPset.mem_full) X) $$ Htie HXk with ⟨%n, #Hn, %HXn⟩
      iunfold cacheAnchor at Hanc
      icases Hanc with ⟨#Hlba, #Hrta, #Hsa, #Hba⟩
      icombine Hsa Hs0 gives %Hss
      have hrn : decide (resp = null) = false := decide_eq_false Hrnn
      simp only [hrn, Bool.not_false]
      (try wp_auto)
      try simp only [htn]
      (try wp_auto)
      wp_apply (wp_Now a.mono (fun τ' mono => iprop((⌜n ≤ τ'⌝ ∗ ⌜a.τ ≤ τ'⌝) ∗
          Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
        as %t ⟨%mono, %s, %τ', ⟨⟨%hn, %hτ⟩, #Hbr, -⟩, -, %Hr, #Hs, %Hext, %sec, %Hwin, -, %HS, %-⟩
      · iframe #
        iapply Clock.readAU_reading
        iunfold Clock.readAU
        iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hmh Ho
        ihave ⟨⟨Ho, -⟩, %h1⟩ := persistent_entails_left (realTimeLb_valid τ' n) $$ [Ho]
        · iframe Ho Hn
        ihave ⟨⟨Ho, -⟩, %h2⟩ := persistent_entails_left (realTimeLb_valid τ' a.τ) $$ [Ho]
        · iframe Ho Hrta
        imodintro
        iframe Ho
        ipureintro
        exact ⟨h1, h2⟩
      icombine Hs Hs0 gives %Hss'
      ihave %Hpair := Clock.readingDrift (a.mono, a.τ) (mono, τ') $$ [Hba Hbr]
      · iframe Hba Hbr
      have hX : X ≤ (τ' : Rat) := by
        have h' : (n : Rat) ≤ (τ' : Rat) := by exact_mod_cast hn
        grind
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
      iapply HΦ
      iframe Hlt
      isplitl; rotate_left
      · ipureintro; rfl
      iunfold cacheRes
      iexists γn, cli, mref, ents', lp, eps, V
      iframe Hm
      iframe #
      iapply Hback
      iunfold entryRes
      iexists _
      iframe He
      simp
      itrivial

end proof

end leasetiming
end EtcdGrove
end Perennial
