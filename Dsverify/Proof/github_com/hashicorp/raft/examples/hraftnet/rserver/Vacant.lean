/-
(hraft_robust R6) **A generation's vacant state** (`srvVacant`, what `raft_arm_at` arms), for `ServerR`'s proof:
* `rst_vacant` (a restart, at the phase `rst`'s resources): `dead_vacant` from the dead crash state, the snapshot
  store's view `lat'` equivalent to the dead state's latest (`latEquiv`: the configuration's servers slice is
  `OpenSnaps`' own, holding the same servers), the compaction frontier lowered to `lo - 1` (`RecOk`'s
  `c ≤ latIdx`), and `RecOk` of the result (the log image's `hi` from `DiskImg.absL`);
* `fresh_vacant` (a first start): the genesis bundle with the views at `freshDur`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Fs
public import Dsverify.Proof.github_com.hashicorp.raft.core.CrashLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.Img

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove

/-! ## The log image's `hi` -/

theorem absL_hi_ge (I : DiskImg) (hI : I.Ok) (stg : w64) :
    ∀ k e, (I.absL stg).m.lookup k = some e → k ≤ uint.nat (I.absL stg).hi := by
  intro k e h
  have hs : ((GMap.ofList (I.ents.map fun e => (uint.nat e.idx, entOf e))).lookup k).isSome := by
    show (I.logM.lookup k).isSome; rw [show I.logM = (I.absL stg).m from rfl, h]; rfl
  rw [ofList_isSome] at hs
  simp only [List.map_map, List.mem_map, Function.comp_def] at hs
  obtain ⟨d, hd, rfl⟩ := hs
  show uint.nat d.idx ≤ uint.nat I.hi
  rw [hi_maxIdx I hI.idx]
  exact le_maxIdx _ _ hd

theorem absL_hi_mem (I : DiskImg) (stg : w64) :
    (I.absL stg).hi = W64 0 ∨ ∃ e, (I.absL stg).m.lookup (uint.nat (I.absL stg).hi) = some e := by
  show I.hi = W64 0 ∨ ∃ e, I.logM.lookup (uint.nat I.hi) = some e
  unfold DiskImg.hi
  cases hl : I.ents.getLast? with
  | none => exact Or.inl rfl
  | some d =>
    right
    have hd : d ∈ I.ents := List.mem_of_getLast? hl
    have hs : (I.logM.lookup (uint.nat d.idx)).isSome := by
      rw [logM_eq, entsB, ofList_isSome]
      simp only [List.map_map, List.mem_map, Function.comp_def]
      exact ⟨d, hd, rfl⟩
    simp only
    exact Option.isSome_iff_exists.1 hs

theorem latIdxD_eq [GooseExts] (lat : SnapLatest) : latIdxD lat = latIdx lat := by
  rcases lat with _ | ⟨m, b⟩ <;> rfl

section vac
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

variable (γ : GNames) (i : SID)

/-! ## The latest, up to its servers slice -/

/-- What `latEquiv` says of the latests' fields. -/
def latEqP (lat lat' : SnapLatest) : Prop :=
  latIdxD lat' = latIdxD lat ∧ latIdx lat' = latIdx lat ∧ latTerm lat' = latTerm lat ∧
    (lat = none ↔ lat' = none) ∧
    (∀ m b, lat = some (m, b) → ∃ m', lat' = some (m', b) ∧ metaEquiv m m')

theorem latestDurV_snapP (rc1 rc2 : RCtx GF) (lat : SnapLatest) (dp : Option DiscPend)
    (h : rc2.snapP = rc1.snapP) : latestDurV γ rc2 i lat dp = latestDurV γ rc1 i lat dp := by
  unfold latestDurV; rw [latestOk_snapP γ rc1 rc2 lat h]

/-- **`latestDurV` over an equivalent latest** (the restart's snapshot store's view). -/
theorem latestDurV_equiv (rc : RCtx GF) (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server)
    (dp : Option DiscPend) :
    latestDurV γ rc i lat dp ∗ latSrvs lat svs ∗ latEquiv lat lat' svs ⊢
      latestDurV γ rc i lat' dp ∗ ⌜latEqP lat lat'⌝ := by
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩
  · iintro ⟨H, -, -⟩
    iframe H
    ipureintro
    refine ⟨rfl, rfl, rfl, Iff.rfl, fun _ _ h => by cases h⟩
  · unfold latEquiv
    iintro ⟨-, -, H⟩
    iexfalso; iexact H
  · unfold latEquiv
    iintro ⟨-, -, H⟩
    iexfalso; iexact H
  · unfold latEquiv latSrvs latestDurV latestOk
    iintro ⟨⟨⟨⟨%e, Hc, %he⟩, Hp, ⟨%ss, Hcv, Hsc⟩, %hm⟩, Hbr⟩, #Hl, ⟨%hq, #Hl'⟩⟩
    obtain ⟨rfl, hv, hid, hidx, hterm, hpeers, hci, hsize⟩ := hq
    unfold cfgVal
    icases Hcv with ⟨#Hs, %hss⟩
    ihave %hq := ownSlice_agree _ _ _ _ _ $$ Hs Hl
    subst hq
    dsimp only
    rw [hidx, hterm, hci, hv, hsize, hpeers]
    iframe Hc Hp Hsc
    isplitl [Hbr]
    · isplitl []
      · isplitl []; · ipureintro; exact he
        isplitl []; · iframe Hl'; ipureintro; exact hss
        ipureintro; exact hm
      icases Hbr with (%hn | ⟨%m0, %b0, %hl, Hb⟩)
      · cases hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        iright
        iexists m', b'
        isplitl []
        · ipureintro; rfl
        rw [hidx, hterm]
        iexact Hb
    · ipureintro
      refine ⟨by simp only [latIdxD]; rw [hidx], by simp only [latIdx]; rw [hidx],
        by simp only [latTerm]; rw [hterm], by simp, fun m0 b0 h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m', rfl, ⟨hv, hid, hidx, hterm, hpeers, hci, hsize⟩⟩

/-- `srvVacant`'s pure facts that `RecOk` reads. -/
def vacP (fx : Bool) (X : SrvDur) : Prop :=
  logOk fx X.A X.s.log X.lo ∧ X.lo ≤ latIdxD X.lat + 1 ∧ X.pend = none ∧ uint.nat X.A.staged ≤ X.s.dur.1 ∧
    (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st)

theorem srvVacant_pure (rc : RCtx GF) (X : SrvDur) :
    srvVacant γ rc i X ⊢ srvVacant γ rc i X ∗ ⌜vacP rc.fx X⌝ := by
  unfold srvVacant
  iintro ⟨Ho, Hdv, Hlc, Htc, Hcc, HL, HS, HSS, %Hp, Hlat, Htp, Hdp⟩
  iframe
  ipureintro
  obtain ⟨hlo, hlc, hvm, htd, hci, hstg, hpend, ⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩ := Hp
  exact ⟨⟨hlo, hlc, hvm, htd, hci, hstg, hpend, ⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩,
    hlo, hll, hpend, hstg, hq5b⟩

/-- **A vacant state at another context's views**: the same log and stable store's views (`ownL`, `ownS`), the
snapshot store's at an equivalent latest `lat'`, the compaction frontier lowered to `lo - 1`. -/
theorem srvVacant_conv (rc1 rc2 : RCtx GF) (X : SrvDur) (lat' : SnapLatest)
    (svs : List github_com.hashicorp.raft.Server) (hsnap : rc2.snapP = rc1.snapP) (hL : rc2.ownL = rc1.ownL)
    (hS : rc2.ownS = rc1.ownS) (hfx : rc2.fx = rc1.fx) :
    srvVacant γ rc1 i X ∗ rc2.ownSS lat' ∗ latSrvs X.lat svs ∗ latEquiv X.lat lat' svs ⊢
      srvVacant γ rc2 i { X with lat := lat', c := X.lo - 1 } ∗ ⌜latEqP X.lat lat'⌝ := by
  iintro ⟨Hv, HSS, #Hl, He⟩
  unfold srvVacant
  icases Hv with ⟨Ho, Hdv, Hlc, Htc, Hcc, HL, HS, -, %Hp, Hlat, Htp, Hdp⟩
  ihave ⟨Hlat, %hq⟩ := latestDurV_equiv γ i rc1 X.lat lat' svs X.dp $$ [Hlat Hl He]
  · iframe Hlat Hl He
  rw [← latestDurV_snapP γ i rc1 rc2 lat' X.dp hsnap]
  obtain ⟨hlo, hlc, hvm, htd, hci, hstg, hpend, ⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩ := Hp
  have hq0 := hq
  obtain ⟨hD, -, -, -, hsm⟩ := hq
  dsimp only
  rw [hL, hS]
  iframe
  ipureintro
  refine ⟨⟨by rw [hfx]; exact hlo, by omega, hvm, htd, hci, hstg, hpend, ⟨hdl, hpd, by rw [hD]; exact hll⟩,
    fun d hd => by have := hcd d hd; omega, hq5a, fun d hd => ?_⟩, hq0⟩
  obtain ⟨m, b, hl, h1, h2⟩ := hq5b d hd
  obtain ⟨m', hl', he⟩ := hsm m b hl
  exact ⟨m', b, hl', by rw [he.2.2.1]; exact h1, by rw [he.2.2.2.1]; exact h2⟩

/-! ## The restart -/

/-- **The restart's vacant state** (see the file header), at the views `A`, `S`, `lat'` of the next generation's
stores (`rc'`: its `ownL`, `ownS`, `ownSS`, `snapP`), with `RecOk`. `hcont`: `RecOk`'s clause on the latest
snapshot's index being stored when a key below it is (not derivable from `deadCore`: r6x/REQUESTS.md R1). -/
theorem rst_vacant_core [ReceiptBoundLe GF (2 ^ 62)] {E : CoPset} (hE : ↑gprotN ⊆ E) (N : Namespace)
    (hEN : ↑N ⊆ E ∧ ↑gprotN ⊆ E \ ↑N) (rc rc' : RCtx GF) (X : SrvDur) (A : LogAbs) (S : StableAbs)
    (lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server)
    (h : rc'.snapP = rc.snapP ∧ A.m = X.A.m ∧ A.ci = X.A.ci ∧ A.staged = W64 0 ∧ S = X.D ∧
      (∃ I : DiskImg, I.Ok ∧ A = I.absL (W64 0))) (hfx : rc'.fx = rc.fx)
    (hcont : X.dp = none → ∀ k e, X.A.m.lookup k = some e → k ≤ latIdx X.lat →
      ∃ e', X.A.m.lookup (latIdx X.lat) = some e') :
    Inv γ ∗ imgFree γ N i ∗ deadCore γ rc i X ∗ latSrvs X.lat svs ∗ rc'.ownL A ∗ rc'.ownS S ∗ rc'.ownSS lat' ∗
      latEquiv X.lat lat' svs ⊢ |={E}=> ∃ X' : SrvDur, srvVacant γ rc' i X' ∗ ⌜RecOk X'⌝ := by
  obtain ⟨hsnap, hAm, hAci, hAst, hS, I, hI, hA⟩ := h
  iintro ⟨#HI, #HF, Hc, #Hl, HL, HS, HSS, He⟩
  imod (dead_vacant γ rc i hE N hEN { rc' with ownSS := fun l => iprop(⌜l = X.lat⌝) } X A S X.lat
      ⟨hAm, hAci, by rw [hAst]; simp, hS, rfl, hsnap⟩ hfx) $$ [HI HF Hc HL HS] with ⟨%X1, Hv, %h1⟩
  · iframe HI HF Hc HL HS; ipureintro; rfl
  obtain ⟨hc0, htp, hA1, hD1, hlat1, hlog1, hdur1, hdp1⟩ := h1
  ihave ⟨Hv, %hq⟩ := srvVacant_conv γ i { rc' with ownSS := fun l => iprop(⌜l = X.lat⌝) } rc' X1 lat' svs
      rfl rfl rfl rfl $$ [Hv HSS He]
  · rw [hlat1]; iframe Hv HSS Hl He
  ihave ⟨Hv, %hp⟩ := srvVacant_pure γ i rc' _ $$ Hv
  imodintro
  iexists _
  iframe Hv
  ipureintro
  obtain ⟨hlo, hll, hpend, hstg, hdpl⟩ := hp
  obtain ⟨hD, hidx, hterm, -, -⟩ := hq
  simp only at hlo hll hpend hstg hdpl
  rw [hlat1] at hidx hterm
  have hAeq : X1.A = I.absL (W64 0) := by rw [hA1, hA]
  refine ⟨htp, hc0, hpend, ?_, ?_, ?_, ?_, ?_, ?_, hstg⟩
  · show X1.lo - 1 ≤ latIdx lat'
    rw [← latIdxD_eq]; omega
  · show ∀ k e, X1.A.m.lookup k = some e → k ≤ uint.nat X1.A.hi
    rw [hAeq]; exact absL_hi_ge I hI _
  · show X1.A.hi = W64 0 ∨ ∃ e, X1.A.m.lookup (uint.nat X1.A.hi) = some e
    rw [hAeq]; exact absL_hi_mem I _
  · intro k hk1 hk2
    have hk1' : latIdx lat' < k := hk1
    have e1 : latIdxD X1.lat = latIdxD X.lat := by rw [hlat1]
    rw [← latIdxD_eq] at hk1'
    exact hlo.2.1 k (by omega) hk2
  · intro d hd
    obtain ⟨m, b, hl, h1', h2'⟩ := hdpl d hd
    show latIdx lat' = d.x ∧ latTerm lat' = d.st
    rw [hl]; exact ⟨h1', h2'⟩
  · intro hdn k e hk hkl
    show ∃ e', X1.A.m.lookup (latIdx lat') = some e'
    rw [hidx, hA1, hAm]
    rw [hA1, hAm] at hk
    rw [hidx] at hkl
    exact hcont (by rw [← hdp1]; exact hdn) k e hk hkl

/-- **The restart's vacant state from the heap-free dead state** (`deadCoreH`, what crosses the crash), at the new
generation's snapshot store view `lat'` whose slice holds the same servers (`latEquiv`). -/
theorem rst_vacant [ReceiptBoundLe GF (2 ^ 62)] {E : CoPset} (hE : ↑gprotN ⊆ E) (N : Namespace)
    (hEN : ↑N ⊆ E ∧ ↑gprotN ⊆ E \ ↑N) (rc rc' : RCtx GF) (X : SrvDur)
    (A : LogAbs) (S : StableAbs) (lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server)
    (h : rc'.snapP = rc.snapP ∧ A.m = X.A.m ∧ A.ci = X.A.ci ∧ A.staged = W64 0 ∧ S = X.D ∧
      (∃ I : DiskImg, I.Ok ∧ A = I.absL (W64 0)))
    (hcont : X.dp = none → ∀ k e, X.A.m.lookup k = some e → k ≤ latIdx X.lat →
      ∃ e', X.A.m.lookup (latIdx X.lat) = some e') :
    Inv γ ∗ imgFree γ N i ∗ deadCoreH γ i rc X svs ∗ rc'.ownL A ∗ rc'.ownS S ∗ rc'.ownSS lat' ∗
      latEquiv X.lat lat' svs ⊢ |={E}=> ∃ X' : SrvDur, srvVacant γ rc' i X' ∗ ⌜RecOk X'⌝ := by
  iintro ⟨#HI, #HF, Hc, HL, HS, HSS, #He⟩
  ihave %hq := latEquiv_pure X.lat lat' svs $$ He
  have hidx : latIdx lat' = latIdx X.lat := by
    rcases hq with ⟨h1, h2⟩ | ⟨m, b, m', h1, h2, he⟩
    · rw [h1, h2]
    · rw [h1, h2]; simp only [latIdx]; rw [he.2.2.1]
  ihave Hc := deadCoreH_fx γ i rc X svs rc'.fx $$ Hc
  ihave Hc := deadCoreH_lat γ i { rc with fx := rc'.fx } X lat' svs $$ [Hc He]
  · iframe Hc He
  ihave ⟨#Hl, #He'⟩ := latEquiv_self X.lat lat' svs $$ He
  iapply (rst_vacant_core γ i hE N hEN { rc with fx := rc'.fx } rc' { X with lat := lat' } A S lat' svs h rfl
    (fun hd k e hk hkl => by
      show ∃ e', X.A.m.lookup (latIdx lat') = some e'
      rw [hidx] at hkl ⊢; exact hcont hd k e hk hkl))
  iframe HI HF Hc HL HS HSS Hl He'

/-! ## The first start -/

/-- **The first start's vacant state**: the genesis bundle, the views at the bootstrapped stores (`bootSst`'s
stable store, `freshDur`'s log, no snapshot). -/
theorem fresh_vacant (rc : RCtx GF) (sst : StableAbs)
    (hsst : sst.ints.lookup (go!"CurrentTerm" : List w8) = (if i ∈ γ.cv γ.g.data then some (W64 1) else none) ∧
      sst.ints.lookup (go!"LastVoteTerm" : List w8) = none) :
    srvBundle γ i ∗ rc.ownL (freshDur γ.cv γ.g i sst).A ∗ rc.ownS sst ∗ rc.ownSS none ⊢
      isSrv γ i ∗ srvVacant γ rc i (freshDur γ.cv γ.g i sst) := by
  unfold srvBundle
  iintro ⟨⟨#Hvot, Hown, Hdur, Htc, Hlcp, Hcc, Hq, -⟩, Hl1, Hkv2, Hssown⟩
  have hid : (initSrv γ.cv γ.g i).dur.1 = 0 := by
    unfold initSrv; split <;> rfl
  have hic : (initSrv γ.cv γ.g i).cidx = 0 := by
    unfold initSrv; split <;> rfl
  iframe Hvot
  unfold srvVacant latestDurV freshDur
  dsimp only
  rw [hid, hic]
  iframe
  isplitr
  · ipureintro
    obtain ⟨h1, h2⟩ := hsst
    by_cases hm : i ∈ γ.cv γ.g.data
    · rw [if_pos hm] at h1
      simp only [initSrv, hm, ite_true]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, ⟨by rw [h2]; rfl, Or.inl rfl⟩, Or.inl ⟨rfl, by rw [h1]; rfl⟩, ?_⟩
      · intro k e h; rw [genesisStore_lookup] at h; split at h
        · subst_vars; cases h; simp [ent]
        · cases h
      · intro k hk1 hk2; have : k = 1 := by simp at hk2; omega
        subst this; rw [genesisStore_lookup]; simp [ent]
      · intro _ k e h; rw [genesisStore_lookup] at h; split at h
        · omega
        · cases h
      · simp [LogAbs.store, LogAbs.empty, latIdxD]
    · rw [if_neg hm] at h1
      simp only [initSrv, hm, ite_false]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, ⟨by rw [h2]; rfl, Or.inl rfl⟩, Or.inl ⟨rfl, by rw [h1]; rfl⟩, ?_⟩
      · intro k e h; simp [LogAbs.store, LogAbs.empty, LogAbs.ins] at h
      · intro k hk1 hk2; simp at hk2; omega
      · intro _ k e h; simp [LogAbs.store, LogAbs.empty, LogAbs.ins] at h
      · simp [LogAbs.store, LogAbs.empty, latIdxD]
  isplitr
  · isplitr; · unfold latestOk; itrivial
    ileft; ipureintro; rfl
  unfold tpRes dpRes
  first
    | (isplitr <;> itrivial)
    | (isplitr; · itrivial
       isplitr; · itrivial
       iexists _; iexact Hq)

end vac

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
