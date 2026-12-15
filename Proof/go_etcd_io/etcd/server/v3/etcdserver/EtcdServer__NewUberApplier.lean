/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__NewUberApplier.lean`. Lean-first (no Rocq
counterpart); placed at the server-construction unit's stage N0 (2026-10-16), unit N1's to prove.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__NewUberApplier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.NewUberApplier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseClaimCurrent

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCall

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The server is the uber applier's
`LeasePrimaryApplier`** (`apply.lpOk`): `LeaseClaimCurrent` and `ApplyLeasePrimary`, borrowing the environment's
lease-primary resource, the server's (`srvLpCtx`'s `srvLpFix`: `srvLR`). -/
theorem srv_lpOk
    (hALP : ∀ (recorded : Bool) (row : LeaseSpenderRow GF), (recorded = false → row = spRow) →
      EtcdServer.ApplyLeasePrimary.specAt (GF := GF) (hG := hG) recorded row)
    (hLCC : EtcdServer.LeaseClaimCurrent.spec (GF := GF) (hG := hG))
    (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) :
    srvLpCtx s γk γ ci cl E ⊢ apply.lpOk E (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s) := by
  iintro #Hctx
  iunfold srvLpCtx at Hctx
  icases Hctx with ⟨#Hpkg, #Hbh, %Hf, %γr, #Hainv⟩
  -- (D67 lead 25) the backend at some installed write protocol `PrW` (`srvBeHookedAny`); `ApplyLeasePrimary` is
  -- generic over it (codex-1 #92 7686115785)
  iunfold srvBeHookedAny at Hbh
  icases Hbh with ⟨%PrW, %TMs, %TMh, %R, %hTM, #HR, #Hbh⟩
  obtain ⟨hfnn, hfix⟩ := Hf
  ihave #Hbh' := Hbh
  iunfold srvBeHooked at Hbh'
  icases Hbh' with ⟨%B0, %bh, %lgh, %gx, %HBp, -⟩
  have hTie : E.BkTie = srvBkTie B0 := HBp.1
  iunfold apply.lpOk
  iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %claim %cl' %Φ' !> ⟨Hch, Hlr⟩ HΦ'
    iunfold apply.lrOwn at Hlr
    icases Hlr with ⟨%B, Htie, HLR⟩
    rw [hfix.lr]
    iunfold srvLR at HLR
    icases HLR with ⟨#Hlf, Hbr, Htt, Hkey⟩
    ihave #Hlf' := Hlf
    iunfold srvLeaseFacts at Hlf'
    icases Hlf' with ⟨%l, %id, %lon, #Hci, -⟩
    ihave Hch := (apply.claimHalf_split _ _).1 $$ Hch
    icases Hch with ⟨Hch, Hck, Hok, Hle⟩
    iapply (hLCC s E.γcl _ claim (some cl') E γr [] rfl) $$ [Hch] [HΦ' Htie Hbr Htt Hkey Hck Hok Hle]
    · iframe Hpkg Hci Hainv; isplitl [Hch]
      · iunfold claimHalfOpt; iexact Hch
      · iapply (BigSepL.bigSepL_nil_intro (PROP := IProp GF) (P := iprop(True))); ipureintro; trivial
    inext
    iintro %b ⟨%Hb, -, Hch⟩
    iapply HΦ'
    isplitr
    · ipureintro; exact Hb
    isplitl [Hch Hck Hok Hle]
    · iapply (apply.claimHalf_split _ _).2; iunfold claimHalfOpt at Hch; iframe Hch Hck Hok Hle
    iunfold apply.lrOwn
    iexists B
    iframe Htie
    rw [hfix.lr]
    iunfold srvLR
    iframe Hlf Hbr Htt Hkey
  · iintro !> %member %cl' %B %Pre %Q %Post %q %L %T %Φ' !> ⟨%Hnw, Hch, Hlr, Htie, #Hhk, Hwt, Hwt2, Hrt, Hcs, HLL, Hev, Hforce, %HLT⟩ HΦ'
    iunfold apply.lrOwn at Hlr
    icases Hlr with ⟨%B', Htie', HLR⟩
    rw [hfix.lr]
    iunfold srvLR at HLR
    icases HLR with ⟨#Hlf, Hbr, Htt, Hkey⟩
    rw [hTie]
    iunfold srvBkTie at Htie Htie'
    icases Htie with %HB
    icases Htie' with %HB'
    subst B B'
    ihave #Hhk' : backend.plHookRO (GF := GF) B0.γB E.f $$ [Hhk]
    · rw [← mvcc.api.etcdStorage_hookIs]; iexact Hhk
    iunfold apply.claimHalf at Hch
    icases Hch with ⟨Hch, Hck, Hok, Hle⟩
    -- (ruling 1) the apply thread's epoch half, the server's (`srvLpFix`)
    ihave Hle : srvLessorEpochAt (GF := GF) (srvRowOf E.lpRow) s γk (mvcc.api.mvccLeases E.γ) cl' $$ [Hle]
    · rw [← hfix.le]; iexact Hle
    -- (S5c, ledger 2026-12-10 pg19) the claim's evidence, the server's (`srvLpFix`), at the lent share's list
    ihave #Hev : srvLPEv (GF := GF) γk E.lg member (cl' + W64 1) L $$ [Hev]
    · iapply srvLPEv_to γk E.lg member (cl' + W64 1) T L
      isplitl [Hev]
      · rw [← hfix.lpev]; iexact Hev
      ipureintro; exact HLT
    have hr : E.lpRow.isSome = false → srvRowOf (GF := GF) E.lpRow = spRow := by
      cases E.lpRow <;> simp [srvRowOf]
    ihave Hclaim : primaryEvidence s E.lpRow.isSome (srvRowOf E.lpRow) γk E.lg member (cl' + W64 1) L
        (mvcc.api.mvccLeases E.γ) B0 Post $$ [Hforce]
    · rw [hfix.force]
      cases E.lpRow
      · iExactEq Hev; rfl
      · iunfold primaryEvidence
        simp only [Option.isSome_some, ↓reduceIte]
        isplitr
        · iexact Hev
        iExactEq Hforce; rfl
    iapply (hALP E.lpRow.isSome (srvRowOf E.lpRow) hr PrW TMs TMh R hTM s γk γ ci cl E γr member B0 (DFrac.own (1 : Qp).half.half) cl' Pre Q Post q L)
      $$ [Hch Hck Hok Hbr Htt Hle Hkey Hwt Hwt2 Hrt Hcs HLL Hclaim] [HΦ']
    · iframe Hpkg Hbh HR Hlf Hainv Hch Hck Hok Hbr Htt Hle Hkey Hhk' Hwt Hwt2 Hrt Hcs HLL Hclaim %Hnw
      isplitr
      · ipureintro; exact hfnn
      first | (rw [hTie]; iunfold srvBkTie; ipureintro; rfl) | (iunfold srvBkTie; ipureintro; rfl)
    inext
    iintro ⟨HPost, Hch, Hck, Hok, Hbr, Htt, Hle, Hkey, Hrt, HLL⟩
    iapply HΦ'
    iframe HPost Hrt HLL
    isplitl [Hch Hck Hok Hle]
    · iunfold apply.claimHalf; iframe Hch Hck Hok; rw [hfix.le]; iexact Hle
    isplitl [Hbr Htt Hkey]
    · iunfold apply.lrOwn
      iexists B0
      rw [hfix.lr, hTie]
      iunfold srvLR
      iunfold srvBkTie
      iframe Hlf Hbr Htt Hkey
      ipureintro; rfl
    first | (rw [hTie]; iunfold srvBkTie; ipureintro; rfl) | (iunfold srvBkTie; ipureintro; rfl)

theorem EtcdServer.NewUberApplier.wp_proof
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hNU : apply.NewUberApplier.spec (GF := GF) (hG := hG))
    (hALP : ∀ (recorded : Bool) (row : LeaseSpenderRow GF), (recorded = false → row = spRow) →
      EtcdServer.ApplyLeasePrimary.specAt (GF := GF) (hG := hG) recorded row)
    (hLCC : EtcdServer.LeaseClaimCurrent.spec (GF := GF) (hG := hG)) :
    EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG) := by
  intro s lg a cl kv au le ci be fg quota wad dq T z Hbuq
  wp_start as ⟨#Hlg, #Hlgz, #Hkv, #Ha, #Hau, #Hle, #Hcl, #Hci, Hbe, #HB, #Hfg, #Hgate, #Hquota, #Hwad,
    #Hal, #HGet, HT⟩
  ihave #Hgate' := Hgate
  iunfold isFeatureGate at Hgate'
  icases Hgate' with ⟨%fi, %K, %Hfi, ⟨%HKs, -⟩, #HEn, -⟩
  wp_auto
  wp_apply hKV s kv $$ []
  · iframe #
  subst Hfi
  wp_auto
  wp_apply HEn $$ [] as %b -
  · ipureintro; exact HKs _ (by simp [serverFeatures])
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #Hvpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  wp_apply hNU _ T z Hbuq $$ [HT] as %ua ⟨HT, %p, %Hua, Hown⟩
  · iframe HT
    iframe #
  iapply HΦ
  iframe Hbe HT
  iexists p, _
  isplitr
  · ipureintro; exact Hua
  isplitr [Hown]
  rotate_left
  · iintro %E %Ch %γk %γ %cix %clu Hbo #Hctx
    ihave #Hlp := srv_lpOk hALP hLCC s γk γ cix clu E $$ Hctx
    iapply Hown $$ %E %Ch Hbo
    iexact Hlp
  all_goals (try (ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

end proof

end EtcdGrove
end Perennial
