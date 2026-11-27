/-
Proof of the spec of the same name (the mvcc store's compaction, units 5b/5c).
The hypotheses are the callees' specs, in the order of `etc/link-lean-first-mvcc.txt`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__Compact
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__checkPrevCompactionCompleted
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__updateCompactRev
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compact
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CmpCb
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`Compact`'s core** (`mvcc.store.Compact.core`, the store's internal statement of
`KV.Compact.contract`), from its callees: what `store.Compact.wp_api` and the watchable store's
`Compact` (`watchableStore.Compact.wp_proof`) rest on. -/
theorem mvcc.store.Compact.core_proof
    (h0 : mvcc.store.checkPrevCompactionCompleted.spec (GF := GF) (hG := hG))
    (h1 : mvcc.store.updateCompactRev.spec (GF := GF) (hG := hG))
    (h2 : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (h3 : mvcc.store.compact.spec (GF := GF) (hG := hG))
    (h4 : zap.Int64.spec (GF := GF) (hG := hG))
    (h5 : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    mvcc.store.Compact.core (GF := GF) (hG := hG) := by
  intro s γ trace rev c P hk dq Pre Q Post S Fok Fce Ffr XB YB te htr hcmp hc hpos1 hS1 hS2
  wp_start as ⟨#Hs, Hright, #HpermR, Hctx, Htrc, HRTok, #HsupM, HS, Hcb, HXB, #HreqB⟩
  ihave #Hs' := Hs
  iunfold mvcc.isStore at Hs'
  iNamed Hs'
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply +noauto sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hwl, HmuP⟩
  wp_auto_lc 1
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.muInv s γ 1)) $$ Hlc1 HmuP with HmuP
  iunfold mvcc.muInv at HmuP
  icases HmuP with ⟨%c', HmuP, Hwr⟩
  iunfold mvcc.muInvAt at HmuP
  iNamed HmuP
  icases mvcc.compactRightR_crev s γ c $$ Hright with ⟨Hcr, Hrclose⟩
  ihave %Hcc := mvcc.crevUB_agree γ.idx _ _ c' c HcM hc $$ HcrevM Hcr
  subst Hcc
  ihave Hmu1 : mvcc.muInvLag s γ c' c' $$ [HcmpM HcrevM HwcM]
  · iunfold mvcc.muInvLag; iframe HcmpM HcrevM HwcM; iframe #; ipureintro; exact ⟨HcM, Int.le_refl c'⟩
  ihave Hright := Hrclose $$ Hcr
  -- `s.b`, read through the right's closer's eighth (M2, the storage side, item 17)
  icases mvcc.compactRightR_take s γ c' $$ Hright with ⟨%o, Hfs, Hq, Hrclose⟩
  wp_apply (h0 s γ mvcc.q8 o hcmp) $$ [$HRTok $Hfs] as %pcc ⟨Hfs, HRTok⟩
  · iframe #
  ihave Hright := Hrclose $$ Hfs Hq
  (try wp_auto)
  wp_apply (h1 s γ rev c' c' P hk dq Pre Q Post S Fok Fce Ffr XB YB hcmp
      (fun h => absurd h (Int.lt_irrefl c')) hpos1 hS1 hS2)
    $$ [$Hmu1 $Hright $HRTok $Hctx $HS $Hcb $HXB] as %ch %prev %cur %err ⟨HRTok, Hback, HS, Hres⟩
  · iframe #
  (try wp_auto)
  wp_apply (h2 trace te _ slice.nil) $$ [Htrc] as Htrc
  · iframe #; iframe Htrc; iapply traceutil.ownFields_nil
  (try wp_auto)
  icases Hres with (⟨⟨%Herr, %Hch, %Hprev, %Hlt, %Hle0⟩, Hmu, Hright, HPost, #Hjob, -, HFok, HYB⟩ |
    ⟨⟨%Hle, %Hprev⟩, ⟨%ec, #Hec, %Herr⟩, Hmu, Hright, HPre, #Hch, HFce, HXB⟩ |
    ⟨⟨%Hch, %Hprev, %Hcur⟩, ⟨%ef, #Hef, %Herr⟩, Hmu, Hright, HPre, HFfr, HXB⟩)
  · subst Herr
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl Hmu Hwr]
    · inext; iunfold mvcc.muInv; iexists (sint.Z rev); iframe Hwr; iexact Hmu
    (try wp_auto)
    icases mvcc.compactRightR_take s γ (sint.Z rev) $$ Hright with ⟨%o', Hfs, Hq, Hrclose⟩
    wp_apply (h3 s γ trace rev prev pcc te mvcc.q8 o' htr) $$ [$Hjob $Hq $Htrc $Hfs]
      as %ch' ⟨#Hch', Hq, Htrc, Hfs⟩
    ihave Hright := Hrclose $$ Hfs Hq
    (try wp_auto)
    iapply HΦ
    iframe Htrc HRTok Hback HS
    ileft
    iframe HPost Hch' HFok HYB
    isplitr
    · ipureintro; exact ⟨rfl, Hlt⟩
    iframe Hright
    iunfold mvcc.compactJobPre at Hjob
    icases Hjob with ⟨-, -, -, #Hlb, -, -⟩
    iexact Hlb
  · subst Herr
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl Hmu Hwr]
    · inext; iunfold mvcc.muInv; iexists c'; iframe Hwr; iexact Hmu
    (try wp_auto)
    wp_if_destruct
    · -- (etcd-io/etcd#21968) `rev == currentRev`: the no-op at the current revision, logged; no error
      ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
      · iPkgInit
      wp_apply h4 as %f1 -
      (try wp_auto)
      wp_apply h4 as %f2 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      (try wp_auto)
      wp_apply h5 lg _ _ $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe Htrc HRTok Hback HS
      iright
      ileft
      iframe Hright HPre Hch HXB
      isplitr
      · ipureintro; exact Hle
      iexists (sint.Z cur); iframe HFce
      iright; ipureintro; exact ⟨rfl, by rw [Hif]⟩
    · (try wp_auto)
      iapply HΦ
      iframe Htrc HRTok Hback HS
      iright
      ileft
      iframe Hright HPre Hch HXB
      isplitr
      · ipureintro; exact Hle
      iexists (sint.Z cur); iframe HFce
      ileft
      isplitl
      · iexists ec; iframe Hec; ipureintro; rfl
      ipureintro; intro h; apply Hif; word
  · subst Herr
    (try wp_auto)
    ihave Hmu : mvcc.muInvAt (GF := GF) s γ 1 c' $$ [Hmu]
    · iapply (mvcc.muInvLag_at s γ c').1; iexact Hmu
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl Hmu Hwr]
    · inext; iunfold mvcc.muInv; iexists c'; iframe Hwr; iexact Hmu
    (try wp_auto)
    -- (etcd-io/etcd#21968) `rev == currentRev` is false past the current revision
    wp_if_destruct
    · exfalso; rw [Hif] at Hcur; exact Int.lt_irrefl _ Hcur
    (try wp_auto)
    iapply HΦ
    iframe Htrc HRTok Hback HS
    iright
    iright
    iframe Hright HPre HFfr HXB
    isplitr
    · ipureintro; exact Hch
    iexists ef; iframe Hef; ipureintro; rfl

theorem mvcc.store.Compact.wp_proof
    (h0 : mvcc.store.checkPrevCompactionCompleted.spec (GF := GF) (hG := hG))
    (h1 : mvcc.store.updateCompactRev.spec (GF := GF) (hG := hG))
    (h2 : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (h3 : mvcc.store.compact.spec (GF := GF) (hG := hG))
    (h4 : zap.Int64.spec (GF := GF) (hG := hG))
    (h5 : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    mvcc.store.Compact.spec (GF := GF) (hG := hG) :=
  mvcc.store.Compact.wp_api (mvcc.store.Compact.core_proof h0 h1 h2 h3 h4 h5)

end proof

end EtcdGrove
end Perennial
