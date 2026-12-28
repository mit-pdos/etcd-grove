/-
Proof of the spec of the same name (the auth plan's S4, 2026-10-24). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Recover
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__refreshRangePermCache
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__setRevision
public import Proof.go_etcd_io.etcd.server.v3.auth.VerdictLemmas
public import Spec.go_uber_org.zap.String
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`Recover`'s step on `beMu`'s guard**, at the write lock (#102 item 6, 2026-12-22): the store open, `recover_swap`;
closed only with auth off, where nothing is swapped (with auth on, the apply thread's share of the backend's names,
in `recoverIn`, excludes it). -/
private theorem beP_recover (R : IProp GF) (M : AuthMode) (γc₀ γc : AuthBkNames) (be be' : AuthBackend) (c : Bool) :
    ⊢ recoverIn (GF := GF) M γc₀ γc -∗ beOkM be' R M γc -∗
      (if c then iprop(authShutM M ∗ authCurInvM M)
        else iprop(∃ γ1 : AuthBkNames, beOkM be R M γ1 ∗ beCurM M 1 γ1)) ={⊤}=∗
      (if c then iprop(authShutM M ∗ authCurInvM M)
        else iprop(∃ γ1 : AuthBkNames, beOkM be' R M γ1 ∗ beCurM M 1 γ1)) ∗ recoverOut M γc₀ γc := by
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hin Hok ⟨%γ1, -, Hc⟩
    imod (recover_swap M γc₀ γc γ1) $$ Hin Hc with ⟨Hc, Hout⟩
    imodintro
    iframe Hout
    iexists γc; iframe Hok Hc
  | true =>
    simp only [↓reduceIte]
    cases M with
    | on γa =>
      simp only [recoverIn, authShutM, authCurInvM]
      iintro ⟨-, -, Hb⟩ - ⟨#Hsh, #Hci⟩
      iunfold authCurInv at Hci
      iinv Hci with >Hi Hclose
      all_goals try exact fun _ _ => CoPset.mem_full
      iunfold curInv at Hi
      icases Hi with ⟨%K, %n, %γ', #Hauth, Htoks, Hdeps, -, Hq, Hrest⟩
      icases Hrest with (⟨-, HoI⟩ | ⟨Hh, -, -⟩)
      · iexfalso
        iapply authOpenAt_shut γa _ $$ HoI Hsh
      · icombine Hb Hq gives %h1_
        obtain ⟨-, h1⟩ := h1_
        subst h1
        iexfalso
        ihave Hw : authBkCur γa 1 γc₀ $$ [Hb Hh]
        · iapply (authBkCur_split_half γa 1 γc₀).2 $$ [Hb Hh]
          iframe Hb Hh
        iapply authBkCur_excess γa _ γc₀ γc₀ $$ Hw Hq
    | offN _ =>
      simp only [recoverOut]
      iintro - - ⟨#H1, #H2⟩; imodintro; iframe H1 H2
    | any =>
      simp only [authShutM]
      iintro - - ⟨H, -⟩; iexfalso; iexact H

theorem auth.authStore.Recover.wp_proof
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (h_setRevision : auth.authStore.setRevision.spec (GF := GF) (hG := hG)) :
    auth.authStore.Recover.spec (GF := GF) (hG := hG) := by
  intro st R M hs N stI be γc₀ γc
  wp_start as ⟨#Hinv, Hown, ⟨%be0, Hbe⟩, Hen, Hca, Htpa, HR, %Hbenn, #Hbeok, Hin, Hfit⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, -, #HbeGuard, ⟨%tp0, -, -⟩, #Hguard, -⟩
  iunfold enabledHalf at Hen
  icases Hen with ⟨%en, Hen, -⟩
  ihave #Hbeok' := Hbeok
  iunfold authBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HRT⟩
  subst Hbi
  (try wp_auto)
  -- replace the backend under `beMu`'s write lock (in `on γa`, its names with it)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$HbeGuard] as ⟨Hlk, HP⟩
  iunfold beP at HP
  icases HP with ⟨%be1, %cl, Hbe', Hcl, HP⟩
  icombine Hbe Hbe' gives %Heq
  subst Heq
  ihave #Hbeok2 := beOkM_of_ok _ _ _ _ $$ Hbeok
  imod (beP_recover R M γc₀ γc _ (GoInterface.ok bi) cl) $$ Hin Hbeok2 HP with ⟨HP, Hout⟩
  ihave Hbe := (typedPointsto_half_split _ _ (1 : Qp)).2 $$ [Hbe Hbe']
  · iframe
  (try wp_auto)
  ihave ⟨Hbe, Hbe'⟩ := (typedPointsto_half_split _ _ (1 : Qp)).1 $$ Hbe
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hbe' Hcl HP]
  · inext; iunfold beP; iexists (GoInterface.ok bi), cl; iframe Hbe' Hcl HP
  (try wp_auto)
  wp_apply HRT as %tx Htx
  ihave Htx := authReadTxOk_recover _ R M γc $$ Htx
  icases Htx with ⟨%ti, %Hti, %Hs, #HRL, #Hreads⟩
  subst Hti
  iunfold authTxReads at Hreads
  icases Hreads with ⟨#Hrd, #HRU⟩
  ihave #Hrd' := Hrd
  iunfold authReaderOk at Hrd'
  icases Hrd' with ⟨-, -, #HRE, #HRR, -⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"RLock" ti.v)) (Val #()))
  iapply HRL $$ %hs %N %γc₀ [HR Hown Hout]
  · iframe HR Hown Hout
  inext
  iintro ⟨%sta, Htok, #Hsnap, Hown, Hout, %Hlast⟩
  obtain ⟨Hlast, Hfitoff⟩ := Hlast
  ihave %Hfit' : ⌜permsFit sta⌝ $$ [Hfit]
  · cases M with
    | on γa =>
      simp only [recoverFit, histLast] at Hlast ⊢
      icases Hfit with %Hf
      ipureintro
      obtain ⟨h1, h2⟩ := Hf
      rw [Hlast] at h1
      cases h1
      exact h2
    | offN _ =>
      ipureintro; exact Hfitoff rfl
    | any =>
      simp only [recoverFit]
      icases Hfit with ⟨-, #Hf⟩
      iapply Hf $$ Hsnap
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthEnabled" ti.v)) (Val #()))
  iapply HRE $$ %sta Htok
  inext
  iintro %enb ⟨Htok, %Henb⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"UnsafeReadAuthRevision" ti.v)) (Val #()))
  iapply HRR $$ %sta Htok
  inext
  iintro %rv ⟨Htok, %Hrv⟩
  (try wp_auto)
  -- the atomic at the state read, the latest (nothing appended)
  wp_apply (h_setRevision st R M rv hs N [] sta) $$ [$Hinv $Hown] as ⟨Hown, -⟩
  · simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil]
    isplitr
    · itrivial
    isplitr
    · iintro !> %x %hx; simp at hx
    ipureintro
    refine ⟨Hlast, Hrv, ?_⟩
    simp
  simp only [List.append_nil]
  (try wp_auto)
  wp_bind (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"refreshRangePermCache"))
    (Val #(GoInterface.ok ti)))
  iapply (h_refresh st R M ti Hs sta (hs ++ N)) $$ [Htok Hca Hown]
  · iframe Hpkg Hinv Hca Hrd Htok Hsnap Hown
    ipureintro; exact ⟨Hfit', fun _ h => by subst h; exact Hlast⟩
  inext
  iintro ⟨Htok, Hca, Hown⟩
  (try wp_auto)
  wp_bind (App (Val #(methods ti.ty go!"RUnlock" ti.v)) (Val #()))
  iapply HRU $$ %sta Htok
  inext
  iintro HR
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hguard] as ⟨Hlk, HP⟩
  iunfold enabledP at HP
  icases HP with ⟨%en', Hen', #Hev0, Hg⟩
  ihave ⟨%Heq, Hen', Hen⟩ := flagAt_agree st M _ en en' $$ Hev0 Hen' Hen
  subst en'
  ihave ⟨Hen, HenQ⟩ := enabled_join st M en $$ [Hen' Hen]
  · iframe Hen' Hen
  -- (E3h) the field's ghost variable set to the read state's flag (the latest)
  imod (enG_update st R M (hs ++ N) en enb (fun γa stl hM hl => by
    subst hM; simp only [histLast] at Hlast; rw [Hlast] at hl; cases hl; exact Henb))
    $$ Hinv Hown Hg HenQ with ⟨Hown, Hg, HenQ⟩
  (try wp_auto)
  ihave #Hev : enabledVerdict M enb $$ []
  · rw [Henb]; iapply enabledVerdict_of_snap M sta $$ Hsnap
  wp_join with [Hen «as» Htpa]
  · -- enabled: not an off mode, so the provider's contract (#89 1d.2)
    ihave %HMon := enabledVerdict_true_isOn M $$ Hev
    ihave Htpa := tpAdmin_F _ _ HMon $$ Htpa
    icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
    ihave #Htpok := HtpokA
    iunfold tokenProviderOkA at Htpok
    icases Htpok with ⟨%tpi, %Htpi, -, #HEnable, -, -, -, -⟩
    subst Htpi
    (try wp_auto)
    wp_bind (App (Val #(methods tpi.ty go!"enable" tpi.v)) (Val #()))
    iapply HEnable $$ [HA] [-]
    · iexact HA
    inext
    iintro HA
    ihave Htpa : tpAdmin st M $$ [HA]
    · rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #
    (try wp_auto)
    wp_join_done
  ihave ⟨Hen', Hen⟩ := enabled_split st M enb $$ [Hen HenQ]
  · iframe Hev Hen HenQ
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
  · inext; iunfold enabledP; iexists enb; iframe Hen' Hg; iexact Hev
  (try wp_auto)
  iapply HΦ
  isplitl [Htpa]
  · iexact Htpa
  simp only [authOwnT]
  iframe HR Hbe Hown Hout
  iunfold tieRes
  iexists enb, sta
  iframe Hev Hca Hsnap
  isplitl [Hen]
  · iexact Hen
  ipureintro
  cases M with
  | on γa =>
    intro stl hl
    simp only [histLast] at Hlast
    rw [Hlast] at hl
    cases hl
    exact ⟨Henb, fun _ => rfl, rfl⟩
  | offN _ => trivial
  | any => trivial

end proof

end EtcdGrove
end Perennial
