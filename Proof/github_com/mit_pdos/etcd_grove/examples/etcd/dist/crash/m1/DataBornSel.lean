/- Lean-first (no Rocq counterpart).

**Selected-owner (`pendingKB`) born-store helpers for restart `bootstrapBackend`** (I-B, I-S, I-F, I-L;
W06 selected-owner port, codex-1 #92 7685082831):
* `pendingGuard`, `pendingKB`, `pendingOut`, `pendingMd`: the pending-guard crash mode (`SrvLentPending`)
  keeping `dghostVar π.wr 1 false ∨ ∃ πs, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs` beside `kbStageB` under
  `srvRetired ρ ∨ …`.
* `setBackend_masks`, `writer_payload_access_tok`, `writer_pending_access_tok`: `cmtN` / `dataBN` / `applyN`
  disjointness and `token γt`-based access inside `SetBackend.specNC`'s `⊤ \ ↑ciN` AU.
* `bornOpenGlue_sel`, `bornRestart_syncFrames_sel`: selected-owner initial restart open (`md0`) depositing
  `Hwr0 : dghostVar π0.wr 1 false` and registering `recSlotB ... (some ρ0, ...)`.
* `bornROpen_swap0`: `SwapAu0` for the first `SetBackend.specNC`, lending `srvLive ρ0 ∗ token γo0` from
  `dataBN` (`.ropen ... (some ρ0)`) to swap `dghostVar π0.wr 1 false` for `ghostVar γ0.cur (1/4) (futPhys π0 γB)`.
* `bornROpen_runName_closed_sel`, `bornRun_tkSaved_sel`, `bornRestartTake_sel`: `.ropen ... (some ρ0)` to
  taken snapshot at `.running (some j) none u r false (some ρ0)`.
* `bornRestartRec_renStep_sel`, `bornInstall_open_sel`, `bornRestartRec_bundle_sel`: recovery rename and
  reopen (`bmJ`), retiring `ρ0` via `srvLive_retire` and reclaiming `ghostVar γA.cur (1/4) γA.ph` from `md0`'s
  `cmtInvLastR` (the abortable `writer_pending_sync` step inside `osAUnc`), and registering `bmJ` via
  `bornOpen_livePin ... (some ρ1)`.
* `bornRun_swap1`: `SwapAu1` for the mutating recovery `SetBackend.specNC`, reassembling full `applyThread`
  via `applyThread_of_Q18`, opening `dataBN` at `.running ... (some ρ1)`, and swapping `dghostVar πJ.wr 1 false`
  for `ghostVar γA.cur (1/4) (futPhys πJ γB2)`.
* `restartDMBSel`: `RestartDM` with `Qd` existential over `owner : Option GName` (preserving `restartDMB` untouched).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornExchange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRestartBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentPending
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 1: Pending-guard mode definitions (`pendingGuard`, `pendingKB`, `pendingOut`, `pendingMd`) -/

section pendingDefs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Pending/selected guard for one physical generation `π` at share `q` of `γ.cur`. -/
def pendingGuard (γ : ApplyNames) (π : ApplyPhys) (q : Qp) : IProp GF :=
  iprop(dghostVar π.wr (DFrac.own 1) false ∨
    ∃ πs : ApplyPhys, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs)

instance pendingGuard_timeless (γ : ApplyNames) (π : ApplyPhys) (q : Qp) :
    Timeless (pendingGuard (GF := GF) γ π q) := by
  unfold pendingGuard; infer_instance

/-- I-B, I-L. Crash payload guarded by `srvRetired ρ ∨ pendingGuard γ π q ∗ kbStageB ...`. -/
def pendingKB (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (Dl Dn : Data) : IProp GF :=
  iprop(srvRetired ρ ∨ pendingGuard γ π q ∗ kbStageB c γc γb r Dl Dn)

instance pendingKB_timeless (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (Dl Dn : Data) :
    Timeless (pendingKB (GF := GF) c γc γb ρ r γ π q Dl Dn) := by
  unfold pendingKB; infer_instance

/-- I-B, I-S. Sync output for a selected-owner backend: retired or cap lower bound. -/
def pendingOut (ρ γc : GName) (D : Data) : IProp GF :=
  iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))

instance pendingOut_persistent (ρ γc : GName) (D : Data) :
    Persistent (pendingOut (GF := GF) ρ γc D) := by
  unfold pendingOut; infer_instance

/-- I-B, I-L. Crash mode `BModeF` at `pendingKB`, `kbStageIC`, and `pendingOut`. -/
def pendingMd (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (q : Qp) (gic gout γt : GName) : BModeF HasLC.hasLC GF :=
  .crash (pendingKB c γc γb ρ r γ π q) (kbStageIC c γb) (pendingOut ρ γc) gic gout γt (gqOf γt)
    rfl (fun _ _ => inferInstance)

end pendingDefs

section selectedWriter
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Each registered generation is current or retired. Neither can have
the unselected write flag. The selected guard supplies a quarter of the
same current-name cell as the worker, which identifies its actual value. -/
theorem writer_registered_rejoin (γ : ApplyNames) (φ : ApplyPhys) (s : ApplyState) (Rw : TRow GF)
    (Lk : TLink GF) (E : CoPset) (he : ↑applyN ⊆ E) :
    inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ (1 : Qp).half.half s ∗
      applyRegd (γ.withPh φ) ∗ pendingGuard (γ.withPh φ) φ (1 : Qp).half.half ⊢
      |={E}=> applyThread γ s := by
  iintro ⟨#Hi, Hthread, #Hreg, HG⟩
  iunfold applyThreadQ at Hthread
  icases Hthread with ⟨Hst, Hcu⟩
  iunfold pendingGuard at HG
  icases HG with (Hw | Hsel)
  · by_cases h : φ = γ.ph
    · subst φ
      imod writer_pending_current_false γ Rw Lk _ E he $$ [$Hi $Hcu $Hw] with Hfalse
      iexfalso; iexact Hfalse
    imod inv_acc he $$ Hi with ⟨Hinv, Hclose⟩
    imod Hinv with Hinv
    iunfold consInv at Hinv
    icases Hinv with ⟨%π, %l, %t, %mi, %w, Hcur, Ha, Hr, -⟩
    icombine Hcu Hcur gives %heq
    obtain ⟨-, rfl⟩ := heq
    icases consParts_ph γ l t mi w $$ [$Ha $Hr] with ⟨-, Hr⟩
    iunfold consRest at Hr
    icases Hr with ⟨Hauth, Hret, -⟩
    iunfold applyRegd at Hreg
    icases Hreg with ⟨%i, #Hidx⟩
    isimp only [show (γ.withPh φ).reg = γ.reg from rfl, show (γ.withPh φ).ph = φ from rfl] at Hidx
    icases reg_lookup γ.reg (l ++ [γ.ph]) i φ $$ [$Hauth $Hidx] with ⟨%hli, -⟩
    have hm : φ ∈ l ++ [γ.ph] := List.mem_of_getElem? hli
    rw [List.mem_append, List.mem_singleton] at hm
    iunfold retiredInv at Hret
    icases (BigSepL.bigSepL_mem_acc (hm.resolve_right h)) $$ Hret with ⟨⟨%mr, -, -, #Hdone, -⟩, -⟩
    icases dghostVar_agree φ.wr false _ true _ $$ Hw Hdone with %heq
    exact absurd heq (by decide)
  icases Hsel with ⟨%πs, -, Hsel⟩
  isimp only [show (γ.withPh φ).cur = γ.cur from rfl] at Hsel
  icombine Hcu Hsel gives %heq
  obtain ⟨-, he'⟩ := heq
  subst πs
  ihave Hthread := (writer_selected_split γ s).2 $$ [$Hst $Hcu $Hsel]
  imodintro; iexact Hthread

/-- I-B, I-L. The running writer as selected at SetBackend. Keep the exact
guard of this generation until the next durable replacement. -/
def selectedWriterB (c : DataNU) (γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) : IProp GF :=
  iprop(∃ (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (IC : Data → Data → IProp GF) (Hk : Data → IProp GF) (gic gout : GName),
    cmtInvKcH γB P W Pk Pkh Pr
      (pendingKB c r.2.2.2 γb ρ r.2.2.1 γ γ.ph (1 : Qp).half.half)
      IC (pendingOut ρ r.2.2.2) gic gout r.1 Hk)

instance (c : DataNU) (γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) :
    Persistent (selectedWriterB (GF := GF) c γb r γB ρ γ) := by
  unfold selectedWriterB; infer_instance

/-- I-S, I-L. With the matching running pin, retirement returns both
quarters of the old generation to the apply worker. -/
theorem selectedWriterB_sync (c : DataNU) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat)
    (γ : ApplyNames) (s : ApplyState) (Rw : TRow GF) (Lk : TLink GF)
    (γB : BNames) (i0 : Fs.Ino) (γt : GName)
    (D : Data) (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    inv applyN (consInv γ Rw Lk) ∗ applyThreadQ γ (1 : Qp).half.half s ∗
      selectedWriterB c γb (γt, i0, r, γc) γB ρ γ ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ applyThread γ s ∗ srvRetired ρ ∗
        ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  iintro ⟨Hi, Hs, Hc, Hr⟩
  iunfold selectedWriterB at Hc
  icases Hc with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, Hc⟩
  iunfold applyThreadQ at Hs
  iapply writer_pending_sync c γf γc γb ρ ρ' γc' r γ s Rw Lk γB P W Pk Pkh Pr i0
    IC (pendingOut ρ γc) gic gout γt Hk D u j hu hj $$ [$Hi $Hs Hc $Hr]
  iExactEq Hc; rfl
end selectedWriter

/-- I-B. Directory-only consumers do not inspect the guard. -/
theorem selectedWriterB_forget [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
    {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [raftAsm : go_etcd_io.raft.v3.Assumptions]
    (c : DataNU) (L : GooseLocalGS GF) (γf γb : GName) (r : GName × Ino × Option Nat × GName)
    (γB : BNames) (ρ : GName) (γ : ApplyNames) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    selectedWriterB c γb r γB ρ γ ⊢ runWriterB c L γf γb r γB (some ρ) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro Hc
  iunfold selectedWriterB at Hc
  icases Hc with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, Hc⟩
  isimp only [runWriterB]
  iexists P, W, Pk, Pkh, pendingGuard γ γ.ph (1 : Qp).half.half, Pr, IC, Hk, gic, gout
  isplitr; · ipureintro; infer_instance
  iExactEq Hc; rfl


/-! ### Part 2: Mask disjointness and `token γt`-based `cmtInvLastR` access -/

section masksAndAccess
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Mask disjointness for opening `dataBN`, `cmtN`, and `applyN` inside `SetBackend.specNC`'s `⊤ \ ↑ciN`. -/
theorem setBackend_masks :
    let E0 : CoPset := ⊤ \ ↑ciN
    (↑dataBN : CoPset) ⊆ E0 ∧
    (↑cmtN : CoPset) ⊆ E0 \ ↑dataBN ∧
    (↑applyN : CoPset) ⊆ (E0 \ ↑dataBN) \ ↑cmtN := by
  intro E0
  have h1 : (↑ciN : CoPset) ## ↑dataBN := by unfold ciN dataBN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑ciN : CoPset) ## ↑cmtN := by
    unfold ciN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h3 : (↑dataBN : CoPset) ## ↑cmtN := by
    unfold dataBN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h4 : (↑ciN : CoPset) ## ↑applyN := by unfold ciN applyN; exact ndot_ne_disjoint nroot (by decide)
  have h5 : (↑dataBN : CoPset) ## ↑applyN := by unfold dataBN applyN; exact ndot_ne_disjoint nroot (by decide)
  have h6 : (↑cmtN : CoPset) ## ↑applyN := by
    unfold cmtN bN applyN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  refine ⟨?_, ?_, ?_⟩
  · intro q hq; exact LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hc => h1 q ⟨hc, hq⟩⟩
  · intro q hq
    exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hc => h2 q ⟨hc, hq⟩⟩,
      fun hd => h3 q ⟨hd, hq⟩⟩
  · intro q hq
    exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun hc => h4 q ⟨hc, hq⟩⟩, fun hd => h5 q ⟨hd, hq⟩⟩, fun hm => h6 q ⟨hm, hq⟩⟩

/-- `↑applyN` lies inside the open-AU mask `((((⊤ \ ↑(dbNs p)) \ ↑osN) \ ↑osShN) \ ↑dataBN)`. -/
theorem openMaskB_applyN (p : GoString) :
    (↑applyN : CoPset) ⊆ ((((⊤ : CoPset) ∖ ↑(dbNs p)) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN := by
  have h1 : (↑applyN : CoPset) ## ↑(dbNs p) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑applyN : CoPset) ## ↑osN := by unfold applyN osN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑applyN : CoPset) ## ↑osShN := by unfold applyN osShN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑applyN : CoPset) ## ↑dataBN := by unfold applyN dataBN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun h => h1 q ⟨hq, h⟩⟩, fun h => h2 q ⟨hq, h⟩⟩,
    fun h => h3 q ⟨hq, h⟩⟩, fun h => h4 q ⟨hq, h⟩⟩

/-- Mask inclusions for `bornInstall_open_sel`: `cmtN ⊆ E`, `memberUN ⊆ E \ ↑cmtN`, `applyN ⊆ E \ ↑cmtN`. -/
theorem bornRec_openMasks_sel (p : GoString) :
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs p)) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN
    (↑cmtN : CoPset) ⊆ E ∧ (↑memberUN : CoPset) ⊆ E ∖ ↑cmtN ∧ (↑applyN : CoPset) ⊆ E ∖ ↑cmtN := by
  intro E
  have hm : (↑memberUN : CoPset) ## ↑dataBN := by
    unfold memberUN dataBN; exact ndot_ne_disjoint nroot (by decide)
  have hd : (↑memberUN : CoPset) ## ↑(dbNs p) := by
    unfold memberUN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑bN : CoPset) ## ↑(dbNs p) := by
    unfold bN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑(dbNs p) : CoPset) ## ↑bN := fun q h => h1 q ⟨h.2, h.1⟩
  have hc : (↑(dbNs p) : CoPset) ## ↑cmtN := by
    unfold cmtN; exact ndot_preserve_disjoint_r _ h2
  have hcD : (↑cmtN : CoPset) ## ↑dataBN := by
    unfold cmtN bN dataBN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hcO : (↑cmtN : CoPset) ## ↑osN := by
    unfold cmtN bN osN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hcS : (↑cmtN : CoPset) ## ↑osShN := by
    unfold cmtN bN osShN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hmO : (↑memberUN : CoPset) ## ↑osN := by
    unfold memberUN osN; exact ndot_ne_disjoint nroot (by decide)
  have hmS : (↑memberUN : CoPset) ## ↑osShN := by
    unfold memberUN osShN; exact ndot_ne_disjoint nroot (by decide)
  have hmC : (↑memberUN : CoPset) ## ↑cmtN := by
    unfold memberUN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have haC : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have ins : ∀ q, q ∉ (↑(dbNs p) : CoPset) → q ∉ (↑osN : CoPset) →
      q ∉ (↑osShN : CoPset) → q ∉ (↑dataBN : CoPset) → q ∈ E := fun q hdb ho hs hdn =>
    LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
      ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, hdb⟩, ho⟩, hs⟩, hdn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact ins q (fun h => hc q ⟨h, hq⟩) (fun h => hcO q ⟨hq, h⟩) (fun h => hcS q ⟨hq, h⟩) (fun h => hcD q ⟨hq, h⟩)
  · intro q hq
    exact LawfulSet.mem_diff.2 ⟨ins q (fun h => hd q ⟨hq, h⟩) (fun h => hmO q ⟨hq, h⟩)
      (fun h => hmS q ⟨hq, h⟩) (fun h => hm q ⟨hq, h⟩), fun h => hmC q ⟨hq, h⟩⟩
  · intro q hq
    exact LawfulSet.mem_diff.2 ⟨openMaskB_applyN p q hq, fun h => haC q ⟨hq, h⟩⟩

/-- `writer_payload_access` using `token γt` alone (no `notCrashed` held across the step). -/
theorem writer_payload_access_tok (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset) (he : (↑cmtN : CoPset) ⊆ E) :
    cmtInvLastR γB P W Pk Pkh Pr KB γt Hk ∗ token γt ⊢
      |={E, E ∖ ↑cmtN}=> ∃ Dl Dn : Data, KB Dl Dn ∗
        (KB Dl Dn ={E ∖ ↑cmtN, E}=∗ token γt) := by
  iintro ⟨#Hi, Ht⟩
  iunfold cmtInvLastR at Hi
  icases Hi with ⟨%Last, -, -, #Hinv⟩
  imod inv_acc he $$ Hinv with ⟨Hb, Hclose⟩
  icases Hb with (Hb | ⟨-, >Htaken⟩)
  rotate_left
  · iexfalso; iapply token_exclusive γt $$ Ht Htaken
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dn, %Dl, %io, Hq, Hdb, >HK, Hlast, Hfk, Hregs, Hct⟩ | Hsw | ⟨Hst, Hds, Hb⟩)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hq Hdb HK Hlast Hfk Hregs Hct] with -
    · inext; ileft; iunfold cmtBodyLast; ileft
      iexists Dn, Dl, io; iframe Hq Hdb HK Hlast Hfk Hregs Hct
    imodintro; iexact Ht
  · -- (#92 landing 2b-3 stage 2) the swapping case
    ihave Hsw := later_mono (cmtSwapL_kb γB P W Pk KB Last) $$ Hsw
    icases Hsw with ⟨%Dl, %Dn, >HK, Hback⟩
    imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hback HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; ileft
      iapply Hback $$ %KB HK
    imodintro; iexact Ht
  icases Hb with (⟨%Dl, %Dn, %io, Hq, Hdb, >HK, Hct⟩ | ⟨%Dn, Hra, Hb⟩)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hds Hq Hdb HK Hct] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      ileft; iexists Dl, Dn, io; iframe Hq Hdb HK Hct
    imodintro; iexact Ht
  icases Hb with (⟨%Dl, %io, Hq, Hfd, >HK⟩ | >Htaken)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hds Hra Hq Hfd HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      iright; iexists Dn; iframe Hra
      ileft; iexists Dl, io; iframe Hq Hfd HK
    imodintro; iexact Ht
  · iexfalso; iapply token_exclusive γt $$ Ht Htaken

/-- `writer_pending_access` without holding `notCrashed` across the step (for `SetBackend.specNC`'s AU). -/
theorem writer_pending_access_tok (γ : ApplyNames) (s : ApplyState) (π : ApplyPhys)
    (Rw : TRow GF) (Lk : TLink GF) (ρ : GName) (q : Qp)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset)
    (he : ↑cmtN ⊆ E) (ha : ↑applyN ⊆ E ∖ ↑cmtN) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ pendingGuard γ π q ∗ KB Dl Dn);
    inv applyN (consInv γ Rw Lk) ∗ applyThread γ s ∗ srvLive ρ ∗
      cmtInvLastR γB P W Pk Pkh Pr K γt Hk ∗ token γt ⊢
      |={E, E ∖ ↑cmtN}=> applyThread γ s ∗ dghostVar π.wr (DFrac.own 1) false ∗
        (ghostVar γ.cur q π ={E ∖ ↑cmtN, E}=∗ srvLive ρ ∗ token γt) := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, Hst, Hl, #Hc, Ht⟩
  imod writer_payload_access_tok γB P W Pk Pkh Pr i0 K γt Hk E he $$ [$Hc $Ht]
    with ⟨%Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  iunfold pendingGuard at HG
  icases HG with (Hw | Hsel)
  · imodintro; iframe Hst Hw
    iintro Hsel
    imod Hback $$ [Hsel HK] with Ht
    · iright; iframe HK; iunfold pendingGuard; iright; iexists π; iframe Hsel; ipureintro; rfl
    imodintro; iframe Hl Ht
  icases Hsel with ⟨%πs, -, Hsel⟩
  imod inv_acc ha $$ Hi with ⟨Hinv, Hclose⟩
  imod Hinv with Hinv
  iunfold applyThread at Hst
  icases Hst with ⟨-, Hcu⟩
  icases consInv_open γ Lk $$ [$Hinv $Hcu] with ⟨Ha, Hb, -⟩
  iunfold curOwn at Ha Hb
  ihave Hfull := (ghostVar_split_half γ.cur 1 γ.ph).2 $$ [$Ha $Hb]
  icombine Hfull Hsel gives %hv
  exfalso; exact Qp_one_add_not_le _ hv.1

/-- Sync-dir frame law for `pendingMd` (matching `bornRestart_syncFrames`). -/
theorem bornRestart_syncFrames_sel [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
    [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [raftAsm : go_etcd_io.raft.v3.Assumptions]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb ρ : GName) (r : Option Nat) (γ : ApplyNames) (π : ApplyPhys) (q : Qp)
    (gic gout γo : GName) (J : Ino) (A : IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) :
    ⊢ bootSyncLaw (pendingMd c γc γb ρ r γ π q gic gout γo)
      (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) := by
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, pendingMd, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

end masksAndAccess

/-! ### Part 3: Selected-owner open (`bornOpenGlue_sel`) and first swap (`bornROpen_swap0`) -/

section selOpenAndSwap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F. Selected-owner twin of `bornOpen_spine`, targeting `BornPh.ropen js γo γc d.db (some ρ)`. -/
theorem bornOpen_spine_sel (c : DataNU) (eqD : backend.Data → backend.Data → Prop)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (d : DA) (n : Nat) (js : Ino) (hs : NamesH) (D : backend.Data) (γo γc ρ : GName)
    (hD : d.db = some D ∨ (d.db = none ∧ D = ∅)) (hz : d.db = none → n = 0)
    (hn0 : n = 0 → metaIdx D = W64 0) (hn1 : n = 1 → ¬ bkPreImageU D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let rest := restCB c eqD (n < 3) (bornWin (some (js, hs, hs)) n) (rmLiveB γf WLb) L g.γR g.γM d;
    ⊢ rest -∗ dsKB c.γ d.prov D D -∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      bbolt.openFileC hs go!"db" D ∗ dbCertP c.γ (n < 3) d.prov D ∗ dsKB c.γ d.prov D D ∗
      ((osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
        bbolt.openFileC hs go!"db" D -∗ rest) ∧
       (∀ (oc : Option (Nat × Nat × Ino)) (i : Ino), ⌜crIno go!"db" hs oc i⌝ -∗
        crOut js (.only [go!"db"]) go!"db" hs (DFrac.own (1 : Qp).half) oc -∗
        srvLive ρ -∗ Robust.dataPinK g.γO (some ρ, i, D, γo, d.prov, γc) -∗
        tokQ γo -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗
        monoNatLbOwn γc (uint.nat (metaIdx D)) -∗ □ (⌜3 ≤ n⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))) -∗
        floorCeilB γf γc (uint.nat (metaIdx D)) -∗
        dataBodyB c eqD L γf g WLb n {d with db := some D} (.ropen js γo γc d.db (some ρ)))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  dsimp only
  iintro H Hds
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpM, Hl0, Hl1, Hos, Hroot⟩
  rcases os with _ | s
  · isimp only [orow_none] at Hos
    icases Hos with ⟨%hME, -⟩
    exact absurd (hME.2.2 (js, hs)) bornWin_some_none
  isimp only [orow_some] at Hos
  icases Hos with ⟨%u, %nl, ⟨%hW, %hss⟩, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  obtain ⟨rfl, rfl, -⟩ := bornWin_some_eq hW
  iunfold rmWinRow at Hdbn
  isimp only [orow_some] at Hdbn
  icases Hdbn with ⟨%hr, Hh⟩
  icases bornOpen_file c L d n hs D hD hz $$ Hdbr Hds with ⟨%habs, Hfile, #Hcert, Hds, Hback⟩
  isplitl [Hh]; · iExactEq Hh; rfl
  isplitl [Hfile]; · iexact Hfile
  isplitr; · iexact Hcert
  isplitl [Hds]; · iexact Hds
  isplit
  · iintro Hh Hfile
    ihave Hdbr := Hback $$ Hfile
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some (js, hs), M, E
    iframe HpR HpM Hl0 Hl1 Hroot
    isplitr; · ipureintro; exact hf
    isimp only [orow_some]
    iexists some hs, nl
    iframe Hcl Hsp Hsc Hdbr Hraw
    isplitr; · ipureintro; exact ⟨hW, hss⟩
    iunfold rmWinRow
    isimp only [orow_some]
    isplitr; · ipureintro; exact hr
    iExactEq Hh; rfl
  · iintro %oc %i %hcr Hout Hl #Hpin Htok H1 H2 H3 #Hlb #Hlf Hfloor
    icases crOut_dbU js hs _ oc $$ Hout with ⟨%hnew, Hn⟩
    obtain ⟨hcur, hpend⟩ := dbPendB_open js hs nl n oc i hss hcr hnew d.db (fun h => ⟨hz (habs.mp h), habs.mp h⟩)
    rcases om with _ | ⟨jm, hm⟩
    · exact absurd (hf.2.1 rfl) (by simp)
    isimp only [orow_some, probeAt_none, linkAt_none, snapOf_none, lvlRow_some] at Hl0 Hl1
    icases Hl0 with ⟨%htop, Hjd, Htd, #Hsd, Hcopy, -⟩
    icases Hl1 with ⟨-, Hjm, Htm, #Hsm, -⟩
    ihave #Hpins : ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) $$ []
    · iapply (BigSepM.bigSepM_forall (Φ := fun k V => imgPinB (GF := GF) g k V)).2
      iintro %k %V %hmV
      iunfold imgPinB; ileft; iexists M; iframe HpM; ipureintro; exact hmV
    ihave Hroot' : dataRootCB c L R $$ [Hroot]
    · iunfold dataRootCBw at Hroot
      isimp only [orow_some] at Hroot
      icases Hroot with ⟨%a, Ha, #Hsp0⟩
      iunfold dataRootCB; iexists a; iframe Ha; iright; iexists js; iexact Hsp0
    simp only [dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i, hd, hm, crOutHA js hs oc, D, M, E, γo, γc, nl
    isplitr
    · ipureintro; exact ⟨hf.1, htop, hpend, rfl, hcur, hf.2.2.2.1, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcopy Hsd Hsm Hsp Hjd Htd Hjm Htm Hsc Hn Hcl Htok H1 H2 H3 Hraw Hfloor Hroot'
    isplitl [Hl]
    · isimp only [ropenPinB]; iframe Hl Hpin
    isplitl
    · iintro !> %D0 %he
      cases he
      iexact Hlb
    · iintro !> %h3 %D0 %he
      cases he
      ihave H := Hlf $$ %h3
      iexact H

/-- I-B, I-F, I-L. Selected-owner atomic open (`md0 = pendingMd`): deposits `dghostVar π0.wr 1 false`
into `pendingKB`, lends `ghostVar γ0.cur (1/2) γ0.ph` to refute the selected arm on abort (returning it
in `Qu`), registers `recSlotB ... (some ρ0, ...)`, and transitions `g.γv` to `.ropen js γo γc odb (some ρ0)`. -/
theorem bornOpenGlue_selStage (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (hs : NamesH) (p : Option Nat) (odb : Option backend.Data) (D : backend.Data)
    (γo γc ρ0 gic gout : GName) (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
    (isRestart : Bool) (Q : DA → Unit → IProp GF)
    (hD : odb = some D ∨ (odb = none ∧ D = ∅))
    (Qu : Option (Nat × Nat × Ino) × Ino → IProp GF)
    (hQu : ∀ y,
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (p, some D) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ x, Q x ()) ∨ ⌜isRestart = true ∧ odb ≠ none⌝)) ⊢ Qu y)
    (S : backend.Data → backend.Data → IProp GF)
    (hS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ Dl Dn, S Dl Dn ⊢ kbStageB c γc g.γb p Dl Dn) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ (w : Robust.WalAbs) (n : Nat), ⌜noRecord w → n < 3⌝ -∗ walBootPin γf w -∗
        monoNatAuthOwn g.γb (1 : Qp).half n ∗ kbStageB c γc g.γb p D D -∗
        monoNatAuthOwn g.γb (1 : Qp).half n ∗ S D D) -∗
      dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) -∗
      ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      srvLive ρ0 -∗ dghostVar π0.wr (DFrac.own 1) false -∗
      tokQ γo -∗ £ 4 -∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      □ (⌜odb = none⌝ → dsKB c.γ p D D) -∗
      bornClient L γd g.γb D odb isRestart Q -∗
      dataOpenUpdC (dataBkPath cfg) js hs D
        (fun Dl Dn => iprop(srvRetired ρ0 ∨ pendingGuard γ0 π0 (1 : Qp).half.half ∗ S Dl Dn))
        (kbStageIC c g.γb) (pendingOut ρ0 γc) gic gout γo (gqOf γo) Qu (fun _ => iprop(True)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let path := dataBkPath cfg
  let pre := iprop(dataStoreB c img eqD L g γd γf WLb ∗
      inv applyN (consInv γ0 TRow.triv Lk) ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) ∗
      ghostVar g.γpv (1 : Qp).half (p, odb) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      srvLive ρ0 ∗ dghostVar π0.wr (DFrac.own 1) false ∗
      tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗
      □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
      bornClient L γd g.γb D odb isRestart Q)
  iintro #Hinit #Hs #HinvA Hv Hpc Hcu0 Hl0 Hwr0 Htok Hlc Hcap #Htie Hau
  ihave Hin : pre $$ [Hv Hpc Hcu0 Hl0 Hwr0 Htok Hlc Hcap Hau]
  · iunfold pre; iframe Hs HinvA Hv Hpc Hcu0 Hl0 Hwr0 Htok Hlc Hcap Htie Hau
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ []
  · iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hp, -⟩
    ipureintro; exact hp.2.1
  obtain ⟨cf, hfs⟩ := hfs
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h := cf.ne; rw [hS] at h; exact h
  simp only [dataOpenUpdC, onFs_eq]
  iintro %P %W %Pk -
  iapply Fs.osAUnc_coiter _ _ _ pre _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold pre at Hin
  icases Hin with ⟨#Hs1, #HinvA1, Hv, Hpc, Hcu0, Hl0, Hwr0, Htok, Hlc, Hcap, #Htie1, Hau⟩
  ihave #Hs' := Hs1
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨#Hinv, -, #Hhand, -⟩
  imod inv_acc (dataBN_sub_openMaskB path) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  have hz : d.db = none → n = 0 := fun h => (hn.2.1 h).1
  have hn1 : n = 1 → ¬ bkPreImageU D := by
    intro h1
    obtain ⟨D', hdb', hnb'⟩ := hn.2.2.1 h1
    rcases hD with h | ⟨h, -⟩
    · rw [h] at hdb'; cases hdb'; exact hnb'
    · rw [h] at hdb'; cases hdb'
  ihave #Hnz3 : □ (⌜3 ≤ n⌝ → floorNz γf) $$ []
  · iintro !> %h3
    iapply floorNz_boot γf w0 (hn.2.2.2 (fun hnr => by rcases hn.1 hnr with h | ⟨h, -⟩ <;> omega)) $$ HB0
  icases bornOpen_restFloor c L γf γc d D n hD hz $$ HK Htie1 Hnz3 with ⟨Hds, Hfl⟩
  imod bornClient_open L γd g.γb D d isRestart Q _ (dataMB_sub_openB path) hD
      $$ Hau Hd Hnc with ⟨Hnc, Hstage, Hclient⟩
  ihave %hn0 : ⌜n = 0 → metaIdx D = W64 0⌝ $$ [Hn Hstage]
  · icases Hstage with (%hpre | #Hcl)
    · ipureintro; intro _; exact bkPreImageU_metaIdx hpre.2
    · iunfold bootClosed at Hcl
      ihave %hv := monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl
      ipureintro; intro h0; omega
  icases bornOpen_spine_sel c eqD L g γf WLb d n js hs D γo γc ρ0 hD hz hn0 hn1 $$ Hc Hds with
    ⟨Hdbn, Hfile, #Hcert, Hds, Hsp⟩
  icases bornOpen_payload c g.γb γc d.prov D n $$ Hds Hcert Hstage Hst Hcap with ⟨Hds, HKs, #Hlb⟩
  icases Hinit $$ %w0 %n [] HB0 [$Hn $HKs] with ⟨Hn, HKs⟩
  · ipureintro; intro hw; rcases hn.1 hw with h | ⟨h, -⟩ <;> omega
  ihave HK : iprop(srvRetired ρ0 ∨ pendingGuard γ0 π0 (1 : Qp).half.half ∗ S D D) $$ [Hwr0 HKs]
  · iright; iframe HKs; iunfold pendingGuard; ileft; iexact Hwr0
  imodintro
  isplitl [Hdbn Hfile HK]
  · isplitl [Hdbn]; · iExactEq Hdbn; rfl
    isplitl [Hfile]; · iExactEq Hfile; rfl
    iExactEq HK; rfl
  iframe Hnc
  isplit
  · -- Abort: abort `Hclient` first (restoring mask to `openMaskB path \ ↑dataBN`), then refute `srvRetired ρ0` via `Hl0` and refute selected arm via `HinvA1 + Hcu0`
    iintro ⟨Hdbn, Hfile, HK⟩
    icases Hclient with ⟨Hab, -⟩
    imod Hab with ⟨Hau, Hd⟩
    icases HK with (#Hret | ⟨HG, HKs⟩)
    · iexfalso; iapply srvLive_retired ρ0 $$ [$Hl0 $Hret]
    iunfold pendingGuard at HG
    icases HG with (Hwr0 | Hsel)
    rotate_left
    · icases Hsel with ⟨%πs, -, Hsel⟩
      imod inv_acc (openMaskB_applyN path) $$ HinvA1 with ⟨Hia, HcloseA⟩
      imod Hia with Hia
      icases consInv_openQ γ0 (1 : Qp).half Lk $$ [$Hia $Hcu0] with ⟨Ha, Hb, -⟩
      iunfold curOwn at Hb
      ihave Hfull := (ghostVar_split_half γ0.cur 1 γ0.ph).2 $$ [$Ha $Hb]
      icombine Hfull Hsel gives %hv
      exfalso; exact Qp_one_add_not_le _ hv.1
    icases Hsp with ⟨Hback, -⟩
    ihave Hc := Hback $$ [Hdbn] [Hfile]
    · iExactEq Hdbn; rfl
    · iExactEq Hfile; rfl
    icases Hfl with ⟨Hback, -⟩
    ihave Hf := Hback $$ Hds
    ihave HKs := hS D D $$ HKs
    icases bornOpen_abort c g.γb γc d.prov D n $$ Hn HKs with ⟨Hn, Hst, Hcap⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc Hf Hst] with -
    · inext; ileft
      iunfold dataRepB
      iexists d
      iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.rest (some (js, hs, hs)) none)
      iframe Hv' Htr
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
      iframe Hc Hf Hst
      iexists w0; iframe HB0; ipureintro; exact hn
    imodintro
    try simp only
    iunfold pre
    iframe Hs1 HinvA1 Hv Hpc Hcu0 Hl0 Hwr0 Htok Hlc Hcap Htie1 Hau
  · -- Commit: register `recSlotB ... (some ρ0, ...)`, update `g.γv` to `.ropen ... (some ρ0)`, return `Hcu0` in `Qu`
    iintro %y ⟨%hcr, #Hrec, Hout⟩
    icases Hclient with ⟨-, Hcommit⟩
    imod Hcommit with ⟨Hd, HQ⟩
    icases Hfl with ⟨-, Hcommit⟩
    imod Hcommit $$ Hlb with ⟨Hfr, #Hfl, #Hfz⟩
    icases (lc_split (n := 1) (m := 3)).1 $$ Hlc with ⟨Hlc, Hrest⟩
    icases (lc_split (n := 1) (m := 2)).1 $$ Hrest with ⟨H1, Hrest⟩
    icases (lc_split (n := 1) (m := 1)).1 $$ Hrest with ⟨H2, H3⟩
    imod bornOpen_slot c img L g γf WLb y.2 d.prov D γo γc (some ρ0) path $$ Hhand Hlc [] with #Hpo
    · isimp only [recSlotB]
      iexists pendingGuard γ0 π0 (1 : Qp).half.half, kbStageIC c g.γb, pendingOut ρ0 γc, gic, gout, P, W, Pk, S
      isplitr; · ipureintro; exact hS
      iExactEq Hrec; rfl
    icases Hsp with ⟨-, Hcommit⟩
    ihave Hb := Hcommit $$ %y.1 %y.2 %hcr Hout Hl0 Hpo Htok H1 H2 H3 Hfl Hfz Hfr
    imod ghostVar_update_halves (BornPh.ropen js γo γc d.db (some ρ0)) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imod ghostVar_update_halves (d.prov, some D) g.γpv _ _ $$ Hpc Hpv with ⟨Hpc, Hpv⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hb] with -
    · inext; ileft
      iunfold dataRepB
      iexists {d with db := some D}
      iframe Hd
      isplitl [Hl1]; · iexact Hl1
      isplitl [Hl2]; · iexact Hl2
      isplitl [Hpv]; · iexact Hpv
      isplitl [Hrow]; · iExactEq Hrow; rfl
      iexists n
      iframe Hn Hpf
      iexists (BornPh.ropen js γo γc d.db (some ρ0))
      isimp only [bornModeB, BornPh.mode]
      iframe Hv' Hb
      iExactEq Htr; rfl
    imodintro
    iapply hQu y
    iframe Hv Hpc Hcu0 HQ

/-- The ordinary selected-owner payload keeps only the stage row. -/
theorem bornOpenGlue_sel (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (hs : NamesH) (p : Option Nat) (odb : Option backend.Data) (D : backend.Data)
    (γo γc ρ0 gic gout : GName) (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF)
    (isRestart : Bool) (Q : DA → Unit → IProp GF)
    (hD : odb = some D ∨ (odb = none ∧ D = ∅))
    (Qu : Option (Nat × Nat × Ino) × Ino → IProp GF)
    (hQu : ∀ y,
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (p, some D) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ x, Q x ()) ∨ ⌜isRestart = true ∧ odb ≠ none⌝)) ⊢ Qu y) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) -∗
      ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      srvLive ρ0 -∗ dghostVar π0.wr (DFrac.own 1) false -∗
      tokQ γo -∗ £ 4 -∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      □ (⌜odb = none⌝ → dsKB c.γ p D D) -∗
      bornClient L γd g.γb D odb isRestart Q -∗
      dataOpenUpdC (dataBkPath cfg) js hs D
        (pendingKB c γc g.γb ρ0 p γ0 π0 (1 : Qp).half.half)
        (kbStageIC c g.γb) (pendingOut ρ0 γc) gic gout γo (gqOf γo) Qu (fun _ => iprop(True)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hi Hv Hpc Hcu Hl Hwr Htok Hlc Hcap #Htie Hau
  ihave Hupd := bornOpenGlue_selStage cfg c img eqD L g γd γf WLb js hs p odb D γo γc ρ0 gic gout
    γ0 π0 Lk isRestart Q hD Qu hQu (kbStageB c γc g.γb p) (fun _ _ => .rfl)
    $$ [] Hs Hi Hv Hpc Hcu Hl Hwr Htok Hlc Hcap Htie Hau
  · iintro !> %w %n - - H; iexact H
  iExactEq Hupd; rfl

/-- I-B, I-L. **First `SetBackend.specNC` swap AU (`SwapAu0`)** at `BornPh.ropen js γo γc odb (some ρ0)`:
combines `Hs0` with `Hcu0` from `Qc0`/`QcS` into full `applyThread γ0 s0`, opens `dataBN` to borrow
`srvLive ρ0 ∗ token γo`, calls `writer_pending_access_tok` on `md0`'s `cmtInvLastR` to trade
`dghostVar π0.wr 1 false` for `ghostVar γ0.cur (1/4) (futPhys π0 γB)`, and restores `dataBN` and
`openOutM` without `Hcu0`. -/
theorem bornROpen_swap0 (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (γo γc ρ0 gic gout : GName) (r : Option Nat) (odb : Option backend.Data)
    (γ0 : ApplyNames) (π0 : ApplyPhys) (Lk : TLink GF) (s0 : ApplyState)
    (path : GoString) (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (io : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := pendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo;
    let Qo := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R y);
    let QoOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      openOutM path γB P W Pk noFsync Qo io md Pr Hk -∗
      ghostVar γ0.st (1 : Qp).half s0 -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γ0 s0 ∗ dghostVar π0.wr (DFrac.own 1) false ∗
        (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB P W Pk noFsync QoOut io md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md Qo QoOut
  iintro #Hs #HinvA Hout Hs0 Hnc
  iunfold openOutM at Hout
  isimp only [md, pendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu0, HR⟩, Hdir⟩
  ihave Hst : applyThread γ0 s0 $$ [Hs0 Hcu0]
  · iunfold applyThread; iunfold curOwn; iframe Hs0 Hcu0
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R0, %jd, %jm, %js0, %i0, %hd, %hm, %hs, %D, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok,
    Hc1, Hc2, Hc3, #Hfl, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, hn0, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  isimp only [ropenPinB] at Hpo
  icases Hpo with ⟨Hl0, #Hpin0⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKc at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB P (W γB) (Pk γB) (Pk γB) (Pr γB)
      (fun Dl Dn => iprop(srvRetired ρ0 ∨ pendingGuard γ0 (futPhys π0 γB) (1 : Qp).half.half ∗ kbStageB c γc g.γb r Dl Dn))
      γo (Hk γB) $$ []
  · iExactEq Hlast; rfl
  iunfold tokQ at Htok
  icases Htok with ⟨Htok, HgqT⟩
  imod writer_pending_access_tok γ0 s0 (futPhys π0 γB) TRow.triv Lk ρ0 (1 : Qp).half.half
      γB P (W γB) (Pk γB) (Pk γB) (Pr γB) io (kbStageB c γc g.γb r) γo (Hk γB)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl0 $Hlast' $Htok]
    with ⟨Hst, Hwr0, HcloseC⟩
  imodintro
  iframe Hnc Hst Hwr0
  iintro Hcu4
  imod HcloseC $$ Hcu4 with ⟨Hl0, Htok⟩
  ihave Htok : tokQ _ $$ [Htok HgqT]
  · iunfold tokQ; iframe Htok HgqT
  imod HcloseD $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Htm Hsc Hdbn Hl0 Htok Hc1 Hc2 Hc3 Hraw Hfr Hroot] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.ropen js γo γc odb (some ρ0))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R0, jd, jm, js, i0, hd, hm, hs, D, M, E, γo, γc, nl
    isplitr; · ipureintro; exact ⟨hR, hown, hpend, hdb, hi0, hmap, rfl, rfl, rfl, hn0, hn1⟩
    iframe HpR Hpins Hcpy H1 H2 H3 Hcd Htd Hcm Htm Hsc Hdbn Hnl Htok Hc1 Hc2 Hc3 Hfl Hfl3 Hraw Hfr Hroot
    isimp only [ropenPinB]; iframe Hl0 Hpin0
  imodintro
  iunfold openOutM
  dsimp only [md, pendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QoOut]
  iframe Hv HR

end selOpenAndSwap

/-! ### Part 4: Selected-owner `.ropen → .running` and recovery take (`bornRestartTake_sel`) -/

section selTake
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem sel_sync_handles_mask : (↑dataHNB : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataBN_dataHNB q ⟨hn, hq⟩⟩

private theorem sel_sync_dir_mask : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h : (↑dataBN : CoPset) ## ↑snapDirN := by
    unfold dataBN snapDirN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

private theorem sel_sync_saved (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (d : DA)
    (eqD : backend.Data → backend.Data → Prop) (M : GMap w64 backend.Data) (E : GMap w64 Unit)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hmap : ∀ (j : Nat) (D' : backend.Data), d.snaps !! j = some D' →
      ∃ (k : w64) (V : backend.Data), uint.nat k = j ∧ E !! k ≠ none ∧ M !! k = some V ∧ eqD V D') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗ □ (∀ k, ⌜E !! k ≠ none⌝ → snapSaved c.γsd k) -∗
      [∗map] j ↦ D' ∈ d.snaps, ∃ (k : w64) (V : backend.Data),
        ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hp #Hs
  iapply (BigSepM.bigSepM_forall (Φ := fun (j : Nat) (D' : backend.Data) =>
    iprop(∃ (k : w64) (V : backend.Data),
      ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗ snapSaved c.γsd k ∗ imgPinB (GF := GF) g k V))).2
  iintro %j %D' %hj
  obtain ⟨k, V, hk, he, hm, hv⟩ := hmap j D' hj
  iexists k, V
  isplitr; · ipureintro; exact ⟨hk, fun D0 h => htrans _ _ _ h hv⟩
  isplitr; · iapply Hs $$ %k %he
  iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64) (V : backend.Data) =>
    imgPinB (GF := GF) g k V) hm) $$ Hp

private theorem sel_sync_register [FsNoErrAll] (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF) (R : Roots)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗ Robust.dataPin g.γR R -∗ ([∗map] k ↦ V ∈ M, imgPinB (GF := GF) g k V) -∗
      £ 1 -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E
        ={⊤ \ ↑dataBN}=∗
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
      ∃ γk γl γh : GName, Robust.dataPinK g.γS (γk, γl, γh) ∗ token γk := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hhand #HpR #Hpins Hlc Hraw
  iunfold dataHandB at Hhand
  icases Hhand with ⟨#Hrest, #Hinv⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #HpR0, #HpM0, #Hsh, #Himgs⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR
  imod inv_acc sel_sync_handles_mask $$ Hinv with ⟨Hrb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
  iunfold dataHBB at Hrb
  icases Hrb with ⟨HrI, HrO, HrK, HrS⟩
  icases imgPinsB_read img L g M $$ [HrI Hpins] with ⟨Hrd, #Himg⟩
  · iunfold imgRdB
    iframe HrI Hpins
    iintro !>
    iexists M0
    iframe HpM0 Himgs
  iunfold imgRdB at Hrd
  icases Hrd with ⟨HrI, -⟩
  ihave Hraw := (snapCrash.snapDirRawM_imgSplit R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb) M E).2
    $$ [Hraw]
  · iframe Hraw Himg
  ihave Hraw := snapCrash.snapDirRawM_monoRm R (config.snapDirOf c.dd) c.γsd (img L) (rmLiveB γf WLb)
    (rmTB γf WLb) M E $$ [] Hraw
  · iintro !> %k Hrm; iunfold rmTB; ileft; iexact Hrm
  ihave Hraw := (snapCrash.snapDirRaw_iff_M R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb)).2 $$ [Hraw]
  · iexists M, E; iexact Hraw
  imod snapCrash.snapDirRaw_alloc (atCtxD L) R (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) _
    $$ Hraw Hos Hsh with ⟨Hkeep, Hpre⟩
  iunfold snapDirKeepR at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hsi, Htk, #Hacc⟩
  imod Robust.dataReg_add g.γS (dirHB c img L γf WLb) (γk, γl, γh) $$ [HrS] with ⟨HrS, #Hps⟩
  · iframe HrS; iunfold dirHB; iframe Hsi Hacc
  imod Hclose $$ [HrI HrO HrK HrS] with -
  · inext; iunfold dataHBB; iframe HrI HrO HrK HrS
  imod snapDirPre_open _ _ _ _ _ _ sel_sync_dir_mask
    (by unfold snapTmpN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide))
    (by unfold Fs.osShN dataBN snapDirN; exact ndot_sub_diff2 _ _ _ (by decide) (by decide)) $$ Hpre
    with ⟨#Hdir, Htmp⟩
  imodintro
  iframe Htmp Hdir
  iexists γk, γl, γh
  iframe Hps Htk

private theorem sel_sync_durable (L : GooseLocalGS GF) (js i : Ino) (hs : NamesH) (nl n : Nat)
    (odb : Option backend.Data) (hp : dbPendB js hs nl (some i) (n = 0 ∧ odb = none)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ commitLbOr L nl -∗ (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗
      ∃ m, ⌜CrashLeaves hs js go!"db" (durNamed i) m⌝ ∗ commitLbOr L m := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hl (#Hdur | %hne)
  · iunfold nameCrash at Hdur
    icases Hdur with ⟨%m, #Hlb, %hc⟩
    iexists m
    isplitr; · ipureintro; exact hc
    iunfold commitLbOr; iright; iexact Hlb
  iexists nl
  iframe Hl
  ipureintro
  intro K hK
  rcases hp K (fun y e E hm hy => hK (y, e, E) hm hy) with h | h
  · exact h
  · exact absurd h.1.2 hne

private theorem sel_sync_name [FsNoErrAll] (sd : GoString) (L : GooseLocalGS GF) (js i : Ino) (odb : Option backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    iprop(onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
      (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) ⊢
    iprop(∃ hs : NamesH, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [onFs_eq, nameAtFQJD, nameAtFQJ, srvRowShare]
  iintro (⟨%R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn, #Hd⟩ |
    ⟨%hne, %R, %d, %b, %dq, %qc, %hs, %hp, #Ho, #Hsh, Hp, Hc, Hn⟩)
  all_goals
    have hb : b = go!"db" := by
      have h := congrArg baseOf hp.1.symm
      rwa [Fs.baseOf_child' _ _ hp.2.1, Fs.baseOf_child' _ _ (by unfold NameOk; decide)] at h
    subst b
    iexists hs
    isplitr; · ipureintro; exact hp.2.2.1
    iframe Hn
    isplitr
    · first | (ileft; iexact Hd) | (iright; ipureintro; exact hne)
    iintro Hn
    iexists R, d, go!"db", dq, qc, hs
    iframe Ho Hsh Hp Hc Hn
    ipureintro; exact hp

/-- I-F, I-S, I-B, I-L. Selected-owner twin of `bornROpen_run_closed`: moves `.ropen js γo γc odb (some ρ)`
directly to `.running none none (uint.nat (metaIdx D)) (γo, i, p, γc) false (some ρ)`, transferring
`ropenPinB` plus one credit straight into `runPinB ... (some ρ)`. -/
theorem bornROpen_run_closed_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (hs : NamesH)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) (hi : hs.cur !! go!"db" = some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs -∗
      (nameCrash (hG := ⟨G, atCtxD L⟩) hs js go!"db" (durNamed i) ∨ ⌜odb ≠ none⌝) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat (metaIdx D)) (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv Hlc HpinLc Hcode Hdur Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hstore, #Hhand, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  iunfold dataRepB at Hi
  icases Hi with ⟨%d, Hd, Hl1, Hl2, Hpv', Hrec, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpv Hpv' with %hpv
  obtain ⟨rfl, hD⟩ := Prod.mk.inj hpv
  iunfold bootClosed at Hcl
  ihave %h3 := monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R, %jd, %jm, %js0, %i0, %hd, %hm, %hs0, %D0, %M, %E, %γo0, %γc0, %nl,
    %hf, #HpR, #Hpins, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Htm, Hsc, Hdbn, #Hnl, Hpo, Htok, Hc1, Hc2, Hc3,
    -, #Hfl3, Hraw, Hfr, Hroot⟩
  obtain ⟨hR, hown, hpend, hdb, hi0, hmap, ejs, eo, ec, -, hn1⟩ := hf
  subst js0; subst γo0; subst γc0
  ihave %eh := osNames_agree (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) hs0 hs $$ Hdbn Hcode
  subst hs0
  rw [hi] at hi0
  cases hi0
  ihave #Hfl' : □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) $$ []
  · iintro !> %D1 %h1
    ihave H := Hfl3 $$ %h3.2 %D1 %h1
    iexact H
  ihave #Hfloor := Hfl' $$ %D %hD.symm
  icases sel_sync_durable L js i hs nl n odb hpend $$ Hnl Hdur with ⟨%m, %hdur, #Hlb⟩
  icases snapCrash.snapDirRawM_savedE R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True))
    (rmLiveB γf WLb) M E $$ Hraw with ⟨Hraw, #Hsaved⟩
  ihave #Hsn := sel_sync_saved c L g d eqD M E htrans hmap $$ Hpins Hsaved
  imod sel_sync_register (G := G) c img L g γf WLb R M E
    $$ Hhand HpR Hpins Hlc Hraw with ⟨Htmp, #Hdir, %γk, %γl, %γh, #Hps, Htk⟩
  have eD : D0 = D := Option.some.inj (hdb.symm.trans hD.symm)
  subst D0
  icases (osNames_halvesB L jm (.except [go!"snap"]) hm).1 $$ Hcm with ⟨Hcm, Hcm'⟩
  imod ghostVar_update_halves (BornPh.running none none (uint.nat (metaIdx D)) (γo, i, d.prov, γc) false (some ρ)) g.γv _ _
    $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hpv' Hrec Hn Hpf Hv' Htr Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hpo HpinLc Htok Htk Hc1 Hc2 Hc3 Hfr Hroot] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv' Hrec
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running none none (uint.nat (metaIdx D)) (γo, i, d.prov, γc) false (some ρ))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst]
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hsn Hfl'
    isplitr; · ipureintro; exact ⟨hpr.1, hpr.2, (fun _ h => by cases h), by simp [hpr.2]⟩
    iexists R, jd, jm, js, i, hd, hm, hs, γo, γk, γl, γh, γc, m
    isimp only [runMemberRest, hpr.2, runDbB, runLendB, lendBB]
    ihave Hpin : runPinB g γo i d.prov γc (some ρ) $$ [Hpo HpinLc]
    · isimp only [ropenPinB] at Hpo
      icases Hpo with ⟨Hl, #Hp⟩
      isimp only [runPinB]
      iframe Hl
      iexists D
      iframe Hp HpinLc
    icases runFileB_init g γo i d.prov γc ρ $$ [$Hpin $Htok] with ⟨Hpin, Htok⟩
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hcm' Htm Hsc Hdbn Hlb Hpin Hps Htok Htk Hc1 Hc2 Hc3 Hroot
    isplitr; · ipureintro; exact ⟨hR, hown, hdur, hi, rfl, fun h => by have := h3.2; omega⟩
    iframe Hfr
    iexists (d.prov, some D); iexact Hpv
  imodintro
  iframe Htmp Hnc Hcode Hfloor Hdir
  iexact Hv

/-- I-F, I-S, I-B, I-L. Name-claim wrapper for `bornROpen_run_closed_sel`. -/
theorem bornROpen_runName_closed_sel_ticket (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat (metaIdx D)) (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv Hlc HpinLc Hname Hnc
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, %hstore, -⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := hstore.2.1
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  icases sel_sync_name sd L js i odb $$ Hname with ⟨%hs, %hi, Hn, Hdur, Hback⟩
  imod bornROpen_run_closed_sel c img eqD L g γd γf WLb js i γo γc ρ p odb D hs htrans hi
    $$ Hs Hcl Hv Hpv Hlc HpinLc Hn Hdur Hnc with ⟨Hnc, Htmp, Hn, Hrest⟩
  imodintro
  iframe Htmp Hnc Hrest
  iapply Hback $$ Hn

/-- Projection for callers without a defragmentation cell. -/
theorem bornROpen_runName_closed_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (js i : Ino) (γo γc ρ : GName) (p : Option Nat)
    (odb : Option backend.Data) (D : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (p, some D) -∗ £ 1 -∗ £ 1 -∗
      (onFs (nameAtFQJD (child sd go!"db") srvRowShare i js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (child sd go!"db") srvRowShare i js))) -∗ |NC={⊤}=>
      (onFs (nameAtFQJ (child sd go!"db") srvRowShare i js) ∗
       monoNatLbOwn γf (uint.nat (metaIdx D)) ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
       ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat (metaIdx D)) (γo, i, p, γc) false (some ρ))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hs Hcl Hv Hpv Hlc HpinLc Hname Hnc
  imod bornROpen_runName_closed_sel_ticket c img eqD L g γd γf WLb js i γo γc ρ p odb D sd htrans
    $$ Hs Hcl Hv Hpv Hlc HpinLc Hname Hnc with ⟨Hnc, -, Hrest⟩
  imodintro
  iframe Hnc Hrest

/-- I-S, I-W. `bornRun_tkSaved` parameterized over `owner : Option GName`. -/
theorem bornRun_tkSaved_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (r : GName × Ino × Option Nat × GName) (owner : Option GName)
    (j : w64) (hj : u < uint.nat j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) -∗
      (SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j) -∗
      |NC={⊤}=> (ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ∗ snapSaved c.γsd j) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Htk Hnc
  icases Htk with (Hsdk | #Hsv)
  · iunfold SDK at Hsdk
    icases Hsdk with (%hz | ⟨%k, %hk, #Hsd⟩)
    · exfalso; omega
    have ek : k = j := by word
    subst k
    iunfold bkImage.srvSnapSd at Hsd
    icases Hsd with (⟨-, #Hsv⟩ | #Hlb)
    · imodintro; iframe Hnc Hv Hsv
    · iunfold dataStoreB at Hs
      icases Hs with ⟨#Hinv, -, -⟩
      ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
        (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
      imod Hacc $$ Hnc with ⟨Hnc, >Hrep, Hclose⟩
      iunfold dataRepB at Hrep
      icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
      icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
      subst hph
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
      icases Hb with ⟨-, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, -,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hfr, -⟩, -⟩
      icases floorCeilB_lb γf γc u (uint.nat j) $$ Hfr Hlb with ⟨-, %hle⟩
      exfalso; omega
  · imodintro; iframe Hnc Hv Hsv

/-- I-B, I-S, I-F, I-L. Selected-owner twin of `bornRestartTake`: transitions `.ropen ... (some ρ)`
to `.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) false (some ρ)` and takes snapshot `j`. -/
theorem bornRestartTake_sel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js i0 : Ino) (γo γc ρ : GName) (r : Option Nat) (D0 : backend.Data) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (j : w64) (hj : uint.nat (metaIdx D0) < uint.nat j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ)) -∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) -∗
      onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) -∗
      (SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j) -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗ £ 1 -∗
      |NC={⊤}=>
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) ∗
        monoNatLbOwn γf (uint.nat (metaIdx D0)) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        ∃ (Dj : Data) (js' isrc : Ino),
          ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) false (some ρ)) ∗
          imgPinB g j Dj ∗ ghostMapElem g.γT j DFrac.discard Dj ∗ □ img L j Dj ∗ snapSaved c.γsd j ∗
          storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js'
            (fun i' => iprop(⌜i' = isrc⌝)) iprop(True) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv Hname Htk Hlc1 HlcPin Hlc2 Hlc3 Hnc
  imod bornROpen_runName_closed_sel c img eqD L g γd γf WLb js i0 γo γc ρ r (some D0) D0 sd htrans
    $$ Hs Hcl Hv Hpv Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, Hv⟩
  · iright; iframe Hname; ipureintro; simp
  imod bornRun_tkSaved_sel c img eqD L g γd γf WLb (uint.nat (metaIdx D0)) (γo, i0, r, γc) (some ρ) j hj
    $$ Hs Hv Htk Hnc with ⟨Hnc, Hv, #Hsv⟩
  imod bornTakeAtCeiling c img eqD L γd γf WLb g (uint.nat (metaIdx D0)) (γo, i0, r, γc) j hj (some ρ)
    $$ Hlc2 Hlc3 Hs Hv Hsv Hnc with ⟨Hnc, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #Himg, Hheld⟩
  imodintro
  iframe Hnc Hname Hfl Hdir
  iexists Dj, js', isrc
  iframe Hv Hip Hlit Himg Hsv Hheld

end selTake

/-! ### Part 5: Recovery rename, reopen with `ρ0` retirement (`writer_pending_sync` mechanism), and second swap (`SwapAu1`) -/

section selRecovery
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem sel_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by simp only [Qp.val_add, Qp.val_quarter, Qp.val_half, Qp.val_one]; grind)

/-- I-B, I-S, I-F, I-L. Rename step of selected-owner restart recovery (`owner = some ρ0`). -/
theorem bornRestartRec_renStep_sel [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)] (j : w64) (J i0 : Ino) (u : Nat)
    (r_tup : GName × Ino × Option Nat × GName) (ρ0 : GName) (D : Data) (γoB : BNames)
    (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db")
    (hlive : Robust.dbLive D) (hg : gnAtB g γf) (hu : u < uint.nat j) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    img L = srvImageM c.γ →
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup false (some ρ0)) -∗
      bornMember c L γd -∗ imgPinB g j D -∗ ghostMapElem g.γT j DFrac.discard D -∗
      □ img L j D -∗ snapSaved c.γsd j -∗
      dbCertS c.γ (some (uint.nat j)) D -∗ □ WLb (uint.nat j) -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γoB.db (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup true (some ρ0)) ∗
          bornInstallReceipt c L γd j ∗ F i)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro hImg
  iintro #Hs Hv #Hmem #Hpin #Hlit #Hi #Hsaved #Hcert #Hw ⟨%R, #HpR, %hok, #HR, #Hpath⟩
  ihave #Himg : srvImageM c.γ j D $$ []
  · rw [← hImg]; iexact Hi
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold renStep
  iright
  isimp only [onFs_eq, fracPlus, srvRowShare]
  iintro %R' %dd %bs %bt %i %old %h %hd %l1 %l2 %hp Hsrc Hdst HF
  obtain ⟨hsrc, hdst', hbs, hbt, hs, ht⟩ := hp
  rw [bootSnap.snapDBPath_child] at hsrc
  have eb := (snapCrash.child_inj (snap.snapDBName_nameOk j) hbs hsrc).2
  have et := (snapCrash.child_inj (show NameOk go!"db" by unfold NameOk; decide) hbt
    (hdst.symm.trans hdst')).2
  subst bs; subst bt
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own l1) h ∗
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup false (some ρ0)) ∗ F i)
    $$ [] [Hsrc Hdst Hv HF]
  rotate_left
  · iframe Hv HF
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    iExactEq Hdst; rfl
  iintro !> ⟨Hsrc, Hdst, Hv, HF⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod dataRepB_open_view c eqD L g γf WLb (some j) none u r_tup false (some ρ0) γd none $$ [$Hv $Hrep] with ⟨Hv, Hg, Hrep⟩
  imod bornInstall_rep c L g γd γf eqD WLb R j J old i h hd l1 l2 u r_tup D (some ρ0) hg hsto.2.1
      hlive hs ht hok hu
    $$ Hmem Himg Hsaved Hpin Hlit Hcert Hw HpR HR Hpath Hv Hrep Hsrc Hdst Hnc
    with ⟨Hnames, Hnc, Hmove⟩
  imodintro
  iframe Hnames Hnc
  isplit
  · iintro Hnames
    imod Hmove $$ %none [Hnames] with ⟨Hout, Hrep, Hv, -⟩
    · isimp only [renFileOut, Fs.logOut, Fs.claimOut]; iframe Hnames
    imod dataRepB_close_view c eqD L g γf WLb (some j) none u r_tup ((none : Option (Nat × Nat)).isSome) (some ρ0) γd none $$ [$Hv $Hg $Hrep] with ⟨Hv, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hout
    icases Hout with ⟨-, Hsrc, Hdst⟩
    imodintro
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    isplitl [Hdst]; · iExactEq Hdst; rfl
    isplitl [Hv]; · iExactEq Hv; rfl
    iexact HF
  iintro %o Hout
  imod Hmove $$ %o Hout with ⟨Hout, Hrep, Hv, Hav⟩
  imod dataRepB_close_view c eqD L g γf WLb (some j) none u r_tup o.isSome (some ρ0) γd none $$ [$Hv $Hg $Hrep] with ⟨Hv, Hrep⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  isplitl [Hout]; · iExactEq Hout; rfl
  iintro %ho
  isimp only [ho] at Hv
  iframe Hv Hav HF

set_option maxHeartbeats 3600000 in
/-- I-B, I-S, I-F, I-L. Shared durable open for restart and live replacement.
The old guard stays inside the commit invariant on retry. On success the
caller packages it with the new floor and the file's directory receipt. -/
theorem bornInstall_open_sel [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γA : ApplyNames) (πJ : ApplyPhys) (M : IProp GF) (Z : Ino → IProp GF)
    (γo γc ρ0 : GName) (r0 : Option Nat) (i0 : Ino) (u : Nat)
    (γoB : BNames) (P0 : BParams) (W0 Pk0 Pkh0 : IProp GF)
    (Pr0 : GMap GoString BktData → IProp GF) (Hk0 : Data → IProp GF)
    (γo' γc' ρ1 gic' gout' : GName) (j : w64) (Dj : Data) (is J : Ino)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf)
    (P : BParams) (W Pk : BNames → IProp GF) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := pendingOut ρ1 γc';
    let bm := pendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1) key)) ∗
        M ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1) key)) ∗
        Z y.2);
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs (config.backendPathOf c.dd))) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN;
    let finish := iprop(srvRetired ρ0 -∗ pendingGuard γA γA.ph (1 : Qp).half.half -∗
      monoNatLbOwn γf (uint.nat j) -∗
      □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) ={E}=∗ M);
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0) key)) ∗
        bornInstallReceipt c L γd j);
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗ bootClosed g.γb -∗
      finish -∗ (∀ i : Ino, M -∗ onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i J) -∗ Z i) -∗
      cmtInvLastR γoB P0 W0 Pk0 Pkh0 Pr0 (pendingKB c γc g.γb ρ0 r0 γA γA.ph (1 : Qp).half.half) γo Hk0 -∗
      srvLive ρ1 -∗ pendingGuard γA πJ (1 : Qp).half.half -∗
      ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      □ (⌜0 < uint.nat j⌝ → floorNz γf) -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      tokQ γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 -∗
      fileAtID (config.backendPathOf c.dd) srvRowShare is J Qr -∗
      newFileM (config.backendPathOf c.dd) false Dj Qu Qc P W Pk bm := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc E finish Qr
  iintro #Hs #HclB Hfinish Hpack #Hlast0 Hl1 HG1 #Hlit #Hi #Hfnz
    ⟨%R0, #HpR0, %hok0, #HR0, #Hpath0⟩ Htok' Hcap' #Hgic' #Hgout' Hlc1 Hlc2 Hfid
  ihave #HimgJ : srvImageM c.γ j Dj $$ []
  · rw [← hImg]; iexact Hi
  icases recv_image_lb c.γ j Dj $$ HimgJ with ⟨%Cj, #HclCj, %hCj⟩
  have hj_meta : uint.nat (metaIdx Dj) = uint.nat j := congrArg uint.nat hCj.2
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hpath_eq : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
  iunfold fileAtID at Hfid
  isimp only [onFs_eq] at Hfid
  icases Hfid with ⟨Hnf, Hv, #Hrec⟩
  iunfold nameAtFQJD at Hnf
  icases Hnf with ⟨%R1, %d1, %b1, %dq1, %qc1, %h, %hp1, #Hos, #Hsh1, Hps1, Hcp1, Hnm1, #Hdur⟩
  obtain ⟨hp_ch, hnb1, hcur1, hfits1⟩ := hp1
  have hdb_ok : NameOk go!"db" := by unfold NameOk; decide
  obtain ⟨hd1, hb1⟩ := snapCrash.child_inj hdb_ok hnb1 (hpath_eq.symm.trans hp_ch)
  subst d1; subst b1
  have hcp_sp := osCallPerm_split (L := atCtxD L) (callKey R1 (config.snapDirOf c.dd)) qc1.half qc1.half
  rw [Qp.half_add_half] at hcp_sp
  icases hcp_sp.1 $$ Hcp1 with ⟨HcpA, HcpB⟩
  icases osPathS_dfracHalf (L := atCtxD L) R1 (config.snapDirOf c.dd) dq1 J $$ Hps1 with ⟨HpsA, HpsB⟩
  have hnm_sp := osNames_frac (L := atCtxD L) J (.only [go!"db"]) Qp.quarter Qp.quarter h
  rw [sel_quarter_add_quarter] at hnm_sp
  isimp only [srvRowShare] at Hnm1
  icases hnm_sp.1 $$ Hnm1 with ⟨HnqA, HnqB⟩
  iunfold newFileM
  dsimp only [bm, pendingMd]
  isplitr; · ipureintro; rfl
  isplitr [Hgic' Hgout']
  rotate_left
  · iframe Hgic' Hgout'
    ihave #Hlaws := writer_pending_laws c γc' g.γb ρ1 (some (uint.nat j)) (γA.withPh πJ) (1 : Qp).half.half
    iExactEq Hlaws; rfl
  isimp only [onFs_eq]
  iexists J, go!"db", .only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun Jx hJx => by simp [hcur1] at hJx⟩
  isplitl [HpsA HcpA]
  · iunfold nameDirF
    iexists R1, config.snapDirOf c.dd, dfracHalf dq1, qc1.half
    iframe Hos Hsh1 HpsA HcpA
    ipureintro; exact ⟨hpath_eq, hdb_ok, hfits1⟩
  isplitl [HnqA]
  · dsimp only [osCrOwn]; iexact HnqA
  -- Continuation `Qu -> Qc` outside `osAUnc`
  isplitr [HpsB HcpB Hpack]
  rotate_left
  · iintro %x %oc %hcr ⟨%hx1, Hv', HM, Hnq2⟩ HcrO
    isimp only [onFs_eq] at Hnq2
    icases Hnq2 with ⟨%h2, %hcur2, Hnq2⟩
    rcases oc with _ | ⟨y, s, i'⟩
    · isimp only [osCrOutO, crOut] at HcrO
      have ex2 : x.2 = is := by
        simp only [crIno, hcur1, Option.some.injEq, Fs.Node.file.injEq] at hcr
        exact hcr.symm
      subst ex2
      ihave %eh := osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h h2 $$ HcrO Hnq2
      subst h2
      ihave Hnm_full : osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own srvRowShare) h $$ [HcrO Hnq2]
      · isimp only [srvRowShare]; iapply hnm_sp.2; iframe HcrO Hnq2
      dsimp only [Qc]
      iframe Hv'
      iapply Hpack $$ %x.2 HM
      isimp only [onFs_eq]
      iunfold nameAtFQJ
      iexists R1, config.snapDirOf c.dd, go!"db", dfracHalf dq1, qc1.half, h
      iframe Hos Hsh1 HpsB HcpB Hnm_full
      ipureintro; exact ⟨hpath_eq, hdb_ok, hcur1, hfits1⟩
    · isimp only [osCrOutO, crOut] at HcrO
      icases HcrO with ⟨%hnone, -, -⟩
      exfalso
      have h1 := hnone.1
      rw [hcur1] at h1
      cases h1
  -- Atomic update `osAUnc`
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h ∗
    withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0) key)) ∗
    finish ∗ srvLive ρ1 ∗ pendingGuard γA πJ (1 : Qp).half.half ∗
    tokQ γo' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) ∗ £ 1 ∗ £ 1) _
    $$ [] [HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2]
  rotate_left
  · iframe HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  iintro !> ⟨HnqB, Hv, Hfinish, Hl1, HG1, Htok', Hcap', Hlc1, Hlc2⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc (dataBN_sub_openMaskB (config.backendPathOf c.dd)) $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases (withBornWriteB_sep γf key _).1 $$ Hv with ⟨Hv, Hfree⟩
  imod dataRepB_write c eqD L g γf WLb (some j) none u (γo, i0, r0, γc) true (some ρ0) γd key
    $$ [$Hv $Hfree $Hrep] with ⟨Hv, Hrep, Hrestore⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok0, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er0, eγc⟩ : γo = γt2 ∧ r0 = d.prov ∧ γc = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er0; subst eγc
  ihave %eR2 := dataPin_agreeB g.γR R2 R0 $$ HpR2 HpR0
  subst R2
  ihave %hJ_eq : ⌜J = js2 ∧ J = J⌝ $$ []
  · iapply bornInstall_directory c L R0 jd js2 J J hok0 hrd2
    iframe HR0 Hpath0 H3
  have eJ : J = js2 := hJ_eq.1
  subst js2
  -- Extract `Hl0 : srvLive ρ0` from `runPinB ... (some ρ0)`
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl0, Hslot0⟩
  isimp only [runTokenB] at Htok0
  imod bornInstall_openCommit c L g γd γf γc ρ0 ρ1 γc' WLb hW R0 j J i02 is hs2 h d Dj
      hlive hpr.2.1 hpr.2.2.2 hcur1 γoB P0 W0 Pk0 Pkh0 Pr0 γo Hk0
      (pendingGuard γA γA.ph (1 : Qp).half.half) (pendingGuard γA πJ (1 : Qp).half.half)
      u hu (config.backendPathOf c.dd)
      $$ Hrec HimgJ Hlit Hdur [] HclB Hfnz [Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow] Hnc
      with ⟨Hnames, Hfile, HK1, Hnc, Hcommit⟩
  · iExactEq Hlast0; rfl
  · dsimp only
    iframe Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow
  imodintro
  isimp only at Hnames
  iframe Hnames Hfile Hnc
  isplitl [HK1]
  · iExactEq HK1; rfl
  isplit
  · iintro ⟨Hnames, Hfile, HK1⟩
    icases Hcommit with ⟨Hab, -⟩
    imod Hab $$ Hnames Hfile [HK1] with
      ⟨⟨Hd, Hpv, Hpv2⟩, Hdbn, HnqB, Htok0, ⟨Hl0, Hfr, Hl1, Hcap', HG1⟩, Htr, Hrow⟩
    · iExactEq HK1; rfl
    ihave Hplain : dataRepB c eqD L g γd γf WLb (live := false) $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hl0 Hslot0 Htok0 Htk
        Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2]
    · iunfold dataRepB
      iexists d
      iframe Hd Hl1d Hl2d Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running (some j) none u (γo, i0, d.prov, γc) true (some ρ0))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr Hsn Hfl0
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, J, i02, hd2, hm2, hs2, γo, γk, γl, γh, γc, nl2
      isimp only [runTokenB]
      iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok0 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
      isimp only [runFileB]; iframe Hl0 Hslot0
    imod Hrestore $$ %(some j) %none %u %(γo, i0, d.prov, γc) %true %(some ρ0) Hv Hplain with ⟨Hv, Hfree, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iExactEq Hrep; rfl
    ihave Hv := (withBornWriteB_sep γf key _).2 $$ [$Hv $Hfree]
    imodintro
    isimp only at HnqB
    isplitl [HnqB]; · iExactEq HnqB; rfl
    iframe Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  · iintro %y ⟨%hcr, #Hrec1, Hout⟩
    icases Hcommit with ⟨-, Hco⟩
    imod Hco $$ %y.1 %y.2 %hcr Hout with
      ⟨⟨%hy1, %hy2⟩, ⟨Hd, Hpv, Hpv2⟩, Hhalf, Hq, -, #Hret, HG0, Hl1, Hfr', Htr', Hrow', #Hlp', #Hfl1, #Hrm⟩
    have ey2 : y.2 = is := hy2
    subst ey2
    isimp only at Hhalf Hq
    imod Hfinish $$ Hret HG0 Hfl1 Hrm with HM
    imod bornOpen_livePin c img L g γf WLb y.2 (some (uint.nat j)) Dj γo' γc' ρ1
        (pendingGuard γA πJ (1 : Qp).half.half) (kbStageIC c g.γb) Out' gic' gout'
        (config.backendPathOf c.dd) P W Pk $$ Hhand Hlc1 Hlc2 Hl1 [] with Hpin'
    · iExactEq Hrec1; rfl
    icases runFileB_init g γo' y.2 (some (uint.nat j)) γc' ρ1 $$ [$Hpin' $Htok'] with ⟨Hpin', Htok'⟩
    imod ghostVar_update_halves
        (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) g.γv _ _
      $$ Hv Hv' with ⟨Hv, Hv'⟩
    iunfold nameCrash at Hdur
    icases Hdur with ⟨%nl1, #Hcl1, %hcl1⟩
    ihave Hplain : dataRepB c eqD L g γd γf WLb (live := false) $$ [Hd Hpv Hrow' Hn Hpf Hv' Htr' Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk
        Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
    · iunfold dataRepB
      iexists (daRenDone (uint.nat j) Dj d)
      iframe Hd Hpv Hrow'
      isplitr; · simp only [daRenDone, optLb]; ipureintro; trivial
      isplitr
      · simp only [daRenDone]
        iapply optLb_orInl WLb iprop(False) (some (uint.nat j)) $$ Hlp'
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr'
      isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => by cases h), rfl⟩
      isplitl [Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
      · iexists R0, jd, jm, J, y.2, hd2, hm2, h, γo', γk, γl, γh, γc', nl1
        isimp only [daRenDone, runDbB, runLendB, lendBB]
        iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Hps Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2
        isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl1, hcur1, rfl, hne1⟩
        iunfold commitLbOr; iright; iexact Hcl1
      isplitr
      · simp only [daRenDone]
        cases hj' : d.snaps !! uint.nat j with
        | none =>
          have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
            apply GMap.ext_iff'.2
            intro t
            by_cases ht : t = uint.nat j
            · subst t; rw [GMap.lookup_delete, hj']
            · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
          rw [he]; iexact Hsn
        | some Dold =>
          icases (BigSepM.bigSepM_delete (Φ := fun t D => iprop(∃ (k : w64) (V : backend.Data),
            ⌜uint.nat k = t ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V)) hj').1 $$ Hsn with ⟨-, Hrest⟩
          iexact Hrest
      · iintro !> %D1 %hD1
        simp only [daRenDone] at hD1
        cases hD1
        rw [hj_meta]; iexact Hfl1
    imod Hrestore $$ %none %none %(uint.nat j) %(γo', y.2, some (uint.nat j), γc') %false %(some ρ1) Hv Hplain with ⟨Hv, Hfree, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iExactEq Hrep; rfl
    ihave Hv := (withBornWriteB_sep γf key _).2 $$ [$Hv $Hfree]
    imodintro
    dsimp only [Qu]
    iframe Hv HM
    isplitr; · ipureintro; exact hy1
    isimp only [onFs_eq]
    iexists h
    iframe Hq
    ipureintro; exact hcur1

/-- I-B, I-S, I-F, I-L. Complete selected-owner `bkRecPartsQ` recovery bundle for `bootstrapBackend.specVseSel`. -/
theorem bornRestartRec_bundle_sel [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hdd : c.dd = cfg.DataDir') (hnf : cfg.UnsafeNoFsync' = false) (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF)
    (γo γc ρ0 : GName) (r0 : Option Nat) (i0 js js' isrc : Ino) (u : Nat)
    (γoB : BNames) (P0 : BParams) (W0 Pk0 Pkh0 : IProp GF)
    (Pr0 : GMap GoString BktData → IProp GF) (Hk0 : Data → IProp GF)
    (γo' γc' ρ1 gic' gout' : GName) (j : w64) (Dj : Data)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := pendingOut ρ1 γc';
    let bm : Fs.Ino → BModeF HasLC.hasLC GF := fun _ =>
      pendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        (ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
        ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
        monoNatLbOwn γf (uint.nat j)) ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
        ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
        ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
        monoNatLbOwn γf (uint.nat j) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        □ WLb (uint.nat j) ∗
        (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')));
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0)) ∗
        bornInstallReceipt c L γd j);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
      srvLive ρ1 -∗ dghostVar πJ.wr (DFrac.own 1) false -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) false (some ρ0)) -∗
      bornMember c L γd -∗
      cmtInvLastR γoB P0 W0 Pk0 Pkh0 Pr0 (pendingKB c γc g.γb ρ0 r0 γA γA.ph (1 : Qp).half.half) γo Hk0 -∗
      bPathQ γoB.db (config.backendPathOf cfg.DataDir') srvRowShare js -∗
      imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      snapSaved c.γsd j -∗ dbCertS c.γ (some (uint.nat j)) Dj -∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      □ WLb (uint.nat j) -∗
      floorNz γf -∗
      tokQ γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      monoNatLbOwn γc' (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 ={⊤}=∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        bkRecPartsQ cfg j Dj γoB (some i0) (some (1 : Qp).half) js' (fun i' => iprop(⌜i' = isrc⌝))
          srvRowShare (some (1 : Qp).half) bm Qu Qc Qr P W Pk := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc Qr
  iintro #Hs #HclB #HinvA Hcu8 Hl1 HwrJ Hv #Hmem #Hlast0 Hbp #Hpin #Hlit #Hi #Hsv #HcertJ #Hdir #Hw0 #Hfnz
    Htok' Hcap' #HcapLb' #Hgic' #Hgout' Hlc1 Hlc2
  imod bornTake_directory c img eqD L γd γf WLb g γoB js $$ [Hbp] with ⟨Hbp, %R0, #HpR0, %hok0, #HR0, #Hpath0⟩
  · iframe Hs; rw [hdd]; iexact Hbp
  imodintro
  iintro %P %W %Pk
  iunfold bkRecPartsQ
  iexists js
  isplitl [Hbp]
  · rw [← hdd]; iexact Hbp
  isplitl [Hv]
  · iintro %D0' - - -
    have hdst : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
    ihave Hren := bornRestartRec_renStep_sel c img eqD L g γd γf WLb j js i0 u (γo, i0, r0, γc) ρ0 Dj γoB
        (fun i' => iprop(⌜i' = isrc⌝)) (config.snapDirOf c.dd) hdst hlive hg hu hImg
      $$ Hs Hv Hmem Hpin Hlit Hi Hsv HcertJ Hw0 []
    · iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0
    iunfold renStep at Hren
    iunfold renStep
    icases Hren with (%hnone | Hren)
    · ileft; ipureintro; exact hnone
    iright
    iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hsto, -⟩
    obtain ⟨cf, hfs⟩ := hsto.2.1
    haveI : FsNoErrAll := by
      have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
        cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
      have h1 := cf.ne; rw [hS] at h1; exact h1
    isimp only [onFs_eq, hdd, srvRowShare] at Hren
    isimp only [onFs_eq, hdd, srvRowShare]
    iintro %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp Hsrc Hdst HF
    ihave Hau := Hren $$ %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp Hsrc Hdst HF
    iapply osAUnc_coiter (L := atCtxD L) _ _ _ _ _ $$ [] Hau
    iintro !> Hau
    ihave Hp := osAUnc_unfold (L := atCtxD L) _ _ _ _ $$ Hau
    unfold osAUncPre
    iintro Hnc
    imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
    imodintro
    iframe Hα Hnc
    isplit
    · icases Hcl with ⟨Hab, -⟩; iexact Hab
    · icases Hcl with ⟨-, Hco⟩
      iintro %o Ho
      imod Hco $$ %o Ho with ⟨Hout, Hq⟩
      imodintro
      isplitl [Hout]; · iExactEq Hout; rfl
      iintro %ho
      icases Hq $$ %ho with ⟨Hv', #Hrec, -⟩
      dsimp only [Qr]
      iframe Hv' Hrec
  · iintro %is Hfid -
    let M := iprop(ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ monoNatLbOwn γf (uint.nat j))
    let Z := fun i : Ino => iprop(ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗ □ WLb (uint.nat j) ∗
      ∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i J'))
    isimp only [← hdd] at Hfid
    simp only [Qc, ← hdd, hnf]
    iapply bornInstall_open_sel c img eqD L g γd γf WLb hW hImg γA πJ M Z
        γo γc ρ0 r0 i0 u γoB P0 W0 Pk0 Pkh0 Pr0 Hk0 γo' γc' ρ1 gic' gout' j Dj is js hlive hu hg P W Pk
      $$ Hs HclB [Hcu8] [] Hlast0 Hl1 [HwrJ] Hlit Hi [] [] Htok' Hcap' Hgic' Hgout' Hlc1 Hlc2 Hfid
    · iintro - HG #Hfl -
      iunfold pendingGuard at HG
      icases HG with (Hwr | Hsel)
      · imod writer_pending_current_false γA TRow.triv Lk (1 : Qp).half.half.half _
          (openMaskB_applyN (config.backendPathOf c.dd)) $$ [$HinvA $Hcu8 $Hwr] with Hfalse
        iexfalso; iexact Hfalse
      icases Hsel with ⟨%πs, -, Hcu4⟩
      icombine Hcu8 Hcu4 gives %heq
      obtain ⟨-, hπs⟩ := heq
      subst πs
      imodintro; dsimp only [M]; iframe Hcu8 Hcu4 Hfl
    · iintro %i ⟨H8, H4, #Hfl⟩ Hname
      dsimp only [Z]; iframe H8 H4 Hfl Hdir Hw0; iexists js; iexact Hname
    · iunfold pendingGuard; ileft; iexact HwrJ
    · iintro !> -; iexact Hfnz
    · iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0

/-- (I-L, I-B, I-S) At SetBackend, the new file is already the running directory entry.
Use its open receipt to select its payload. The old generation's retirement supplied the
full apply half. Return the same receipt with the new quarter installed. -/
theorem bornRun_swap_held (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) (key : Option GName := none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := pendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJOut := fun y => iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1) key)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutMH path γB2 P W Pk Pkh noFsync QcJOut i1 md Pr Hk -∗
      applyThread γA s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗ dghostVar πJ.wr (DFrac.own 1) false ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutMH path γB2 P W Pk Pkh noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJOut
  iintro #Hs #HinvA Hout Hst Hnc
  iunfold openOutMH at Hout
  isimp only [md, pendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, HR⟩, Hdir⟩
  iunfold dataStoreB at Hs
  icases Hs with ⟨#HinvD, -, -⟩
  have hM := setBackend_masks
  imod inv_acc hM.1 $$ HinvD with ⟨Hi, HcloseD⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hi] with ⟨Hnc, >Hrep⟩
  icases (withBornWriteB_sep γf key _).1 $$ Hv with ⟨Hv, Hfree⟩
  imod dataRepB_write c eqD L g γf WLb none none u (γo', i1, r', γc') false (some ρ1) γd key
    $$ [$Hv $Hfree $Hrep] with ⟨Hv, Hrep, Hrestore⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok1, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er', eγc⟩ : γo' = γt2 ∧ r' = d.prov ∧ γc' = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er'; subst eγc
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl1, Hslot1⟩
  ihave #Hcmt0 := Hcmt
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  ihave #Hlast' : cmtInvLastR γB2 P (W γB2) (Pk γB2) (Pkh γB2) (Pr γB2)
      (fun Dl Dn => iprop(srvRetired ρ1 ∨ pendingGuard γA (futPhys πJ γB2) (1 : Qp).half.half ∗ kbStageB c γc' g.γb d.prov Dl Dn))
      γo' (Hk γB2) $$ []
  · iExactEq Hlast; rfl
  isimp only [runTokenB] at Htok1
  imod writer_pending_access_tok γA s (futPhys πJ γB2) TRow.triv Lk ρ1 (1 : Qp).half.half
      γB2 P (W γB2) (Pk γB2) (Pkh γB2) (Pr γB2) i1 (kbStageB c γc' g.γb d.prov) γo' (Hk γB2)
      ((⊤ \ ↑ciN) \ ↑dataBN) hM.2.1 hM.2.2 $$ [$HinvA $Hst $Hl1 $Hlast' $Htok1]
    with ⟨Hst, HwrJ, HcloseC⟩
  imodintro
  iframe Hnc Hst HwrJ
  iintro Hcu4'
  imod HcloseC $$ Hcu4' with ⟨Hl1, Htok1⟩
  ihave Hplain : dataRepB c eqD L g γd γf WLb (live := false) $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hl1 Hslot1 Htok1 Htk
      Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2]
  · iunfold dataRepB
    iexists d
    iframe Hd Hl1d Hl2d Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.running none none u (γo', i1, d.prov, γc') false (some ρ1))
    iframe Hv' Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
    iframe Hsn Hfl0
    isplitr; · ipureintro; exact hpr
    iexists R2, jd, jm, js2, i02, hd2, hm2, hs2, γo', γk, γl, γh, γc', nl2
    isimp only [runTokenB]
    iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok1 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
    isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
    isimp only [runFileB]; iframe Hl1 Hslot1
  imod Hrestore $$ %none %none %u %(γo', i1, d.prov, γc') %false %(some ρ1) Hv Hplain with ⟨Hv, Hfree, Hrep⟩
  imod HcloseD $$ [Hrep] with -
  · inext; ileft; iExactEq Hrep; rfl
  ihave Hv := (withBornWriteB_sep γf key _).2 $$ [$Hv $Hfree]
  imodintro
  iunfold openOutMH
  dsimp only [md, pendingMd]
  iframe Hcmt0 Hdir
  iexists oc
  dsimp only [QcJOut]
  iframe Hv HR

theorem bornRun_swap (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := pendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk -∗
      applyThread γA s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗ dghostVar πJ.wr (DFrac.own 1) false ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk) :=
  bornRun_swap_held c img eqD L g γd γf WLb u γo' γc' ρ1 gic' gout' r' γA πJ Lk s path γB2 P W Pk Pk noFsync R i1 Pr Hk

/-- I-B, I-L. **Second (mutating) `SetBackend.specNC` swap AU (`SwapAu1`)** at
`BornPh.running none none u (γo', i1, r', γc') false (some ρ1)`:
unpacks `Hcu8 ∗ Hcu4` (reclaimed by retiring `ρ0` in `bornInstall_open_sel`) from `QcJ`, reassembles
**full `applyThread γA s`** via `applyThread_of_Q18`, opens `dataBN` to borrow `srvLive ρ1 ∗ token γo'`,
calls `writer_pending_access_tok` on `bmJ`'s `cmtInvLastR` to trade `dghostVar πJ.wr 1 false` for
`ghostVar γA.cur (1/4) (futPhys πJ γB2)`, and closes back to `openOutM ... QcJOut ...`. -/
theorem bornRun_swap1 (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (γo' γc' ρ1 gic' gout' : GName) (r' : Option Nat)
    (γA : ApplyNames) (πJ : ApplyPhys) (Lk : TLink GF) (s : ApplyState)
    (path : GoString) (γB2 : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (R : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i1 : Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let md := pendingMd c γc' g.γb ρ1 r' γA πJ (1 : Qp).half.half gic' gout' γo';
    let QcJ := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗ R y);
    let QcJOut := fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γo', y.2, r', γc') false (some ρ1)) ∗ R y);
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      inv applyN (consInv γA TRow.triv Lk) -∗
      openOutM path γB2 P W Pk noFsync QcJ i1 md Pr Hk -∗
      applyThreadQ γA (1 : Qp).half.half.half s -∗
      |NC={⊤ \ ↑ciN, ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN}=>
        applyThread γA s ∗ dghostVar πJ.wr (DFrac.own 1) false ∗
        (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN, ⊤ \ ↑ciN}=∗
          openOutM path γB2 P W Pk noFsync QcJOut i1 md Pr Hk) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro md QcJ QcJOut
  iintro #Hs #HinvA Hout Hst8 Hnc
  iunfold openOutM at Hout
  isimp only [md, pendingMd] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, Hcu8, Hcu4, HR⟩, Hdir⟩
  ihave Hst : applyThread γA s $$ [Hst8 Hcu8 Hcu4]
  · iapply applyThread_of_Q18 γA s $$ [$Hst8 $Hcu8 $Hcu4]
  iapply bornRun_swap c img eqD L g γd γf WLb u γo' γc' ρ1 gic' gout' r'
    γA πJ Lk s path γB2 P W Pk noFsync R i1 Pr Hk $$ Hs HinvA [Hv HR Hdir] Hst Hnc
  iunfold openOutM
  dsimp only [pendingMd]
  iframe Hcmt Hdir
  iexists oc
  iframe Hv HR

end selRecovery

/-! ### Part 6: `restartDMBSel` (`Qd` existential over `owner : Option GName`) -/

section modeSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-S, I-L. Selected-owner `RestartDM`: identical to `restartDMB` except `Qd` is existential
over `owner : Option GName` (matching `bornActive`, which already exists in `RestartDMB.lean`). -/
def restartDMBSel (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) : RestartDM GF where
  Qd γd γf γB i Dn := iprop((∃ owner : Option GName, bornRunCode c img eqD L γd γf (WLb L γf) γB i (metaIdx Dn) owner) ∗
    monoNatLbOwn γf (uint.nat (metaIdx Dn)) ∗
    snapDirInvH (hG := ⟨G, Robust.atCtxD L⟩) (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)))
  RD _ _ := iprop(True)
  Tk γd γf γB i _ a := bornActive c img eqD L γd γf (WLb L γf) γB i a
  TkS γd γf s _ γB i _ a := iprop(bornActive c img eqD L γd γf (WLb L γf) γB i a ∗
    (letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; iprop(srvCfgFieldAddr s go!"DataDir" ↦□ c.dd)))
  Mem _ _ _ γr nid _ := (∃ r : GName, γr.raft.raft = { γ0 with reg := r }) ∧ γ0.snapLoc nid = some c.γsd
  Rm _ γf k := rmTB γf (WLb L γf) k
  Cb _ γf n := WLb L γf n

theorem restartDMBSel_sd (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (γd γf γsd : GName) (γB : BNames) (i : Ino) (Dn : backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    (restartDMBSel c img eqD WLb γ0 L).Qd γd γf γB i Dn ⊢
      Robust.SDK (bkImage.srvSnapSd γsd γf) (uint.nat (metaIdx Dn)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  simp only [restartDMBSel]
  iintro ⟨-, #Hlb, -⟩
  iunfold Robust.SDK
  iright
  iexists metaIdx Dn
  isplitr
  · ipureintro; rfl
  iintro !>
  iunfold bkImage.srvSnapSd
  iright
  iexact Hlb

theorem restartDMBSel_tkMono (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (γd γf : GName) :
    ∀ (γB : BNames) (i J : Ino) (a a' : w64), uint.Z a ≤ uint.Z a' →
      (restartDMBSel c img eqD WLb γ0 L).Tk γd γf γB i J a ⊢
      (restartDMBSel c img eqD WLb γ0 L).Tk γd γf γB i J a' :=
  fun γB i J a a' hle => bornActive_mono c img eqD L γd γf (WLb L γf) γB i a a' hle

theorem restartDMBSel_snapDir (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    (L : GooseLocalGS GF) (sd' : GoString) (img' : w64 → backend.Data → IProp GF) (P : GName → Prop)
    (hsd : config.snapDirOf c.dd = sd') (himg : img L = img') (hP : P c.γsd) :
    ∀ (γd γf : GName) (γB : BNames) (i : Ino) (D : backend.Data),
      (restartDMBSel c img eqD WLb γ0 L).Qd γd γf γB i D ⊢
      (restartDMBSel c img eqD WLb γ0 L).Qd γd γf γB i D ∗
        ∃ γs : GName, ⌜P γs⌝ ∗
          snapDirInvH (hG := ⟨G, Robust.atCtxD L⟩) sd' γs img' ((restartDMBSel c img eqD WLb γ0 L).Rm γd γf) := by
  intro γd γf γB i D
  subst hsd himg
  simp only [restartDMBSel]
  iintro ⟨Hc, #Hlb, #Hsd⟩
  iframe Hc Hlb Hsd
  ipureintro; exact hP


variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B, I-L. The running pin and the writer for that exact pin. -/
def selectedRunCode (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) (key : Option GName := none) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (ρ : GName) (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf WLb (defrag := key) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ) key) ∗
    selectedWriterB c g.γb r γB ρ γ)

/-- I-S. The member and its selected writer between replacements. -/
def selectedActive (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) (key : Option GName := none) : IProp GF :=
  iprop(selectedRunCode c img eqD L γd γf WLb γB i a γ key ∗ bornMember c L γd)

/-- I-S. An ordinary batch raises the bound without changing the selected writer. -/
theorem selectedActive_mono (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a a' : w64) (γ : ApplyNames) (hle : uint.Z a ≤ uint.Z a') (key : Option GName := none) :
    selectedActive c img eqD L γd γf WLb γB i a γ key ⊢ selectedActive c img eqD L γd γf WLb γB i a' γ key := by
  unfold selectedActive selectedRunCode
  iintro ⟨⟨%ρ, %g, %u, %r, %hx, Hs, Hv, Hw⟩, Hm⟩
  iframe Hm
  iexists ρ, g, u, r
  iframe Hs Hv Hw
  ipureintro
  refine ⟨hx.1, hx.2.1, Nat.le_trans hx.2.2 ?_⟩
  have := uint_nat_eq a
  have := uint_nat_eq a'
  omega

/-- I-S. The active ticket with the writer chosen by this swap.
Keep the binding under the same ticket as the writer. A defrag can change
the current file without changing that ticket. Only a new open replaces both. -/
def selectedActiveAt (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) (ρ : GName) (key : Option GName := none) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop((∃ (g : DataGB) (u : Nat) (r : GName × Ino × Option Nat × GName),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf WLb (defrag := key) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ) key) ∗
    selectedWriterB c g.γb r γB ρ γ ∗ runMoveCellB L r.1 r.2.1 γB) ∗ bornMember c L γd)

theorem selectedActiveAt_forget (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Ino) (a : w64) (γ : ApplyNames) (ρ : GName) (key : Option GName := none) :
    selectedActiveAt c img eqD L γd γf WLb γB i a γ ρ key ⊢ selectedActive c img eqD L γd γf WLb γB i a γ key := by
  unfold selectedActiveAt selectedActive selectedRunCode
  iintro ⟨H, Hm⟩
  iframe Hm
  icases H with ⟨%g, %u, %r, Hx, Hs, Hv, Hw, -⟩
  iexists ρ, g, u, r
  iframe Hx Hs Hv Hw

/-- I-S, I-L. The receipt, including the same retirement name and token in
the running phase and the commit invariant. The apply names are those
returned by bootstrap, including the physical names filled in by open. The
read mode stays available to the next snapshot opener. -/
def selectedQd (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (rd : Bool) (γ : ApplyNames) (γd γf : GName) (γB : BNames) (i : Ino) (D : Data) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(selectedActive c img eqD L γd γf (WLb L γf) γB i (metaIdx D) γ ∗
    ⌜γ.rd = rd⌝ ∗ floorNz γf ∗ (∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb) ∗
    monoNatLbOwn γf (uint.nat (metaIdx D)) ∗
    snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)))

/-- I-S, I-L. The same outgoing writer stays pinned from take through rename.
The phase changes to logged on success. Retirement waits for directory sync. -/
abbrev selectedTakenAt (logged : Bool) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (i J : Ino) (j : w64) (D : Data) (ρ : GName) (γ : ApplyNames) (key : Option GName := none) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  bornTakenAt logged c img eqD L γd γf WLb i J j D (some ρ)
    (fun γb r γB => selectedWriterB c γb r γB ρ γ) key

/-- I-S. The store at the current apply names. Both sides of take retain
the owner, the running pin and the guard for this worker. -/
def selectedStore (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) (ic : Cluster → Prop) (γ : ApplyNames) (key : Option GName := none) : SrvStore GF :=
  let taken := fun i J j D => iprop(∃ ρ : GName,
    selectedTakenAt false c img eqD L γd γf (WLb L γf) i J j D ρ γ key)
  { bornSrvStore c img eqD WLb L γd γf (img L) taken ic with
    Tk := fun γB i _ a => selectedActive c img eqD L γd γf (WLb L γf) γB i a γ key }

/-- I-S. The selected store uses the same ceiling and directory update. -/
theorem selectedStore_take (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (ic : Cluster → Prop) (γ : ApplyNames) (c0 : Nat) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    takePinned L (selectedStore c img eqD WLb L γd γf ic γ key) c0 := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  exact bornSrvStore_takeWith c img eqD WLb L γd γf ic c0 some
    (fun ρ γb r γB => selectedWriterB c γb r γB ρ γ) key

/-- I-S, I-F. The in-flight ticket determines the retirement name before
the rename. The logged ticket at that same name is available on success. -/
theorem selectedStore_renStep [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (ρ : GName) (γ : ApplyNames) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db") (hlive : Robust.dbLive D)
    (hImg : letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    withBornWriteB γf key (selectedTakenAt false c img eqD L γd γf (WLb L γf) old J j D ρ γ key) ∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ∗ □ WLb L γf (uint.nat j) ⊢
      ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (WLb L γf) (defrag := key) ∗
        bornMember c L γd ∗ renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γo (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(withBornWriteB γf key (selectedTakenAt true c img eqD L γd γf (WLb L γf) old J j D ρ γ key) ∗
          bornInstallReceipt c L γd j ∗ F i)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Htk, Hconf, Hwl⟩
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨Htk, Hfree⟩
  isimp only [selectedTakenAt, bornTakenAt] at Htk
  icases Htk with ⟨%g, %a, %r, %γB, %hx, #Hs, Hv, #Hm, Hrest⟩
  iexists g
  iframe Hs Hm
  isplitr; · ipureintro; exact hx.1
  iapply bornInstall_renStepAt c img eqD L γd γf (WLb L γf) j J old D γo F dsn hdst hlive (some ρ)
    (fun γb r γB => selectedWriterB c γb r γB ρ γ) key hImg $$ [Hv Hrest Hfree $Hconf $Hwl]
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree
  iunfold bornTakenAt
  iexists g, a, r, γB
  iframe Hs Hv Hm Hrest
  ipureintro; exact hx

/-- I-S. The open's internal output retains the old guard while the
filesystem returns its remaining directory share. -/
def selectedOpenQu (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (γt γc ρ ρ0 : GName) (γ : ApplyNames) (J : Ino) (u : Nat)
    (key : Option GName := none) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(⌜y.1 = none⌝ ∗ withBornWriteB γf key (ghostVar g.γv (1 : Qp).half
    (BornPh.running none none u (γt, y.2, some u, γc) false (some ρ) key)) ∗
    (srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗ □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k)) ∗
    onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h)))

/-- I-S, I-L. The same receipt with the reassembled path, ready for SetBackend. -/
def selectedOpenQo (L : GooseLocalGS GF) (g : DataGB) (γf : GName) (WLb : Nat → IProp GF)
    (γt γc ρ ρ0 : GName) (γ : ApplyNames) (J : Ino) (u : Nat) (path : GoString)
    (key : Option GName := none) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, y.2, some u, γc) false (some ρ) key)) ∗
    srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗ onFs (nameAtFQJ path srvRowShare y.2 J) ∗
    □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k))

/-- The open operation has committed the replacement when it supplies Qo.
The outgoing guard and the new running pin stay with that receipt. -/
theorem selectedOpenQo_retired (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) (γt γc ρ ρ0 : GName) (γ : ApplyNames) (J : Ino)
    (u : Nat) (path : GoString) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    ∀ y, selectedOpenQo L g γf WLb γt γc ρ ρ0 γ J u path key y ⊢ srvRetired ρ0 := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro y
  unfold selectedOpenQo
  iintro ⟨-, Hret, -⟩
  iexact Hret

/-- I-B, I-L, I-S. Live SetBackend. On a successful durable open,
bornInstall_openCommit gives the outgoing guard to the file receipt.
Combine it with the worker's quarter. Use the incoming open's own commit
invariant to select the new generation and return its ticket. -/
theorem selectedStore_swap (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (g : DataGB) (hg : gnAtB g γf)
    (j : w64) (J : Ino) (γt γc ρ ρ0 gic gout : GName) (γ : ApplyNames) (π : ApplyPhys)
    (ψ : ApplyPhys) (Lk : TLink GF) (s : ApplyState) (i : Ino) (γB : BNames)
    (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    let path := config.backendPathOf c.dd
    let u := uint.nat j
    let md := pendingMd c γc g.γb ρ (some u) γ π (1 : Qp).half.half gic gout γt
    let R := fun i' => iprop(onFs (nameAtFQJ path srvRowShare i' J) ∗
      □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k))
    let R' := fun i' => iprop(onFs (nameAtFQJ path srvRowShare i' J) ∗ backend.inoCur γB.db (1 : Qp).half.half i' ∗
      □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k))
    let Qo := selectedOpenQo L g γf WLb γt γc ρ ρ0 γ J u path key;
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗ bornMember c L γd -∗
      (∀ (B : BNames) (opened : Ino), backend.inoPark B.db opened (gqOf γt) -∗
        |==> runMoveCellB L γt opened B) -∗
      applyRegd γ -∗ inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
      openOutMH path γB P W Pk Pkh false Qo i md Pr Hk -∗
      applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
      |NC={⊤ ∖ ↑ciN, ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN}=>
        srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
        (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN, ⊤ ∖ ↑ciN}=∗
          withBornWriteB γf key (selectedActiveAt c img eqD L γd γf WLb γB i j (γ.withPh (futPhys π γB)) ρ key) ∗ R' i) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path u md R R' Qo
  iintro #Hs #Hmem Hbind #Hreg #Hi Hout Hst Hnc
  iunfold openOutMH at Hout
  isimp only [md, pendingMd] at Hout
  isimp only [Qo, selectedOpenQo] at Hout
  icases Hout with ⟨#Hcmt, ⟨%oc, Hv, #Hret, HG, HR⟩, Hdir⟩
  have he : (↑applyN : CoPset) ⊆ ⊤ ∖ ↑ciN := by
    intro q hq
    exact LawfulSet.mem_diff.1 (LawfulSet.mem_diff.1 (setBackend_masks.2.2 q hq)).1 |>.1
  have hj := writer_registered_rejoin (γ.withPh ψ) γ.ph s TRow.triv Lk _ he
  rw [show (γ.withPh ψ).withPh γ.ph = γ from rfl] at hj
  imod hj $$ [$Hi $Hst $Hreg $HG] with Hst
  imod bornRun_swap_held c img eqD L g γd γf WLb u γt γc ρ gic gout (some u)
    (γ.withPh ψ) π Lk s path γB P W Pk Pkh false (fun x => R x.2) i Pr Hk key
    $$ Hs Hi [Hv HR Hdir] Hst Hnc with ⟨Hnc, Hst, Hwr, Hclose⟩
  · iunfold openOutMH
    dsimp only [pendingMd]
    isplitr; · iExactEq Hcmt; rfl
    iframe Hdir
    iexists oc
    dsimp only [R]; iframe Hv HR
  imodintro
  iframe Hret Hnc Hst Hwr
  iintro Hcu
  imod Hclose $$ Hcu with Hout
  iunfold openOutMH at Hout
  isimp only [pendingMd] at Hout
  icases Hout with ⟨#Hnew, ⟨%oc', Hv, HR⟩, -, Hino, #Hpark⟩
  -- Bind only the newly opened writer, after the authority swap has completed.
  imod Hbind $$ %γB %i Hpark with #HmoveCell
  imodintro
  icases HR with ⟨HRn, #HRm⟩
  dsimp only [R']
  iframe HRn Hino HRm
  icases (withBornWriteB_sep γf key _).1 $$ Hv with ⟨Hv, Hfree⟩
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree
  iunfold selectedActiveAt
  iframe Hmem
  iexists g, u, (γt, i, some u, γc)
  iframe Hs Hv HmoveCell
  isplitr; · ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
  iunfold selectedWriterB
  iexists P, (W γB), (Pk γB), (Pkh γB), (Pr γB), (kbStageIC c g.γb), (Hk γB), gic, gout
  iExactEq Hnew; rfl

/-- I-S, I-B, I-L. The live file update starts with the logged rename.
Its commit transfers the outgoing guard to the new open receipt. No
apply-thread share is borrowed while the file operation can still retry. -/
theorem selectedStore_open [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (g : DataGB) (hg : gnAtB g γf) (γ : ApplyNames) (π : ApplyPhys)
    (old J : Ino) (j : w64) (D : Data) (hlive : Robust.dbLive D)
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (ρ0 γt γc ρ gic gout : GName) (F : Ino → IProp GF) (is : Ino)
    (P : BParams) (W Pk : BNames → IProp GF) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let path := config.backendPathOf c.dd;
    let u := uint.nat j;
    let md := pendingMd c γc g.γb ρ (some u) γ π (1 : Qp).half.half gic gout γt;
    let M := iprop(srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗
      □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k));
    let Z := fun i => iprop(srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗
      onFs (nameAtFQJ path srvRowShare i J) ∗ □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k));
    let Qr := fun i => iprop(withBornWriteB γf key (selectedTakenAt true c img eqD L γd γf WLb old J j D ρ0 γ key) ∗
      bornInstallReceipt c L γd j ∗ F i);
    let Qu := selectedOpenQu L g γf WLb γt γc ρ ρ0 γ J u key;
    let Qo := selectedOpenQo L g γf WLb γt γc ρ ρ0 γ J u path key;
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗ bootClosed g.γb -∗ floorNz γf -∗
      srvLive ρ -∗ dghostVar π.wr (DFrac.own 1) false -∗ tokQ γt -∗
      monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout DFrac.discard (pendingOut ρ γc) -∗
      fileAtID path srvRowShare is J Qr -∗ £ 3 -∗ newFileM path false D Qu Qo P W Pk md := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path u md M Z Qr Qu Qo
  iintro #Hs #Hcl #Hnz Hl Hwr Ht Hcap #Hic #Hout Hfile Hlc
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, %hsto, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold fileAtID at Hfile
  isimp only [onFs_eq, Qr, selectedTakenAt, bornTakenAt] at Hfile
  icases Hfile with ⟨Hname, Htk, #Hrec, -⟩
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨Htk, Hfree⟩
  icases Htk with ⟨%g0, %a, %r, %γB, %hx, -, Hv, -, #Hwriter, -, #Hlit, #Himg, -, Hroots⟩
  have eg := gnAtB_agree hx.1 hg
  subst g0
  obtain ⟨γo, i0, r0, γc0⟩ := r
  have ei : i0 = old := hx.2.1
  subst i0
  iunfold selectedWriterB at Hwriter
  icases Hwriter with ⟨%P0, %W0, %Pk0, %Pkh0, %Pr0, %IC, %Hk0, %gic0, %gout0, #Hcmt⟩
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hlc with ⟨-, Hlc⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨H1, H2⟩
  ihave Hlive := bornInstall_open_sel c img eqD L g γd γf WLb hW hImg γ π M Z γo γc0 ρ0 r0 old a
    γB P0 W0 Pk0 Pkh0 Pr0 Hk0 γt γc ρ gic gout j D is J hlive hx.2.2 hg P W Pk key
    $$ Hstore Hcl [] [] Hlast Hl [Hwr] Hlit Himg [] Hroots Ht Hcap Hic Hout H1 H2 [Hname Hv Hfree]
  · iintro #Hret HG - #Hrm; imodintro; dsimp only [M]; iframe Hret HG Hrm
  · iintro %i ⟨#Hret, HG, #Hrm⟩ Hpath; dsimp only [Z]; iframe Hret HG Hpath Hrm
  · iunfold pendingGuard; ileft; iexact Hwr
  · iintro !> -; iexact Hnz
  · iunfold fileAtID
    isimp only [onFs_eq]
    iframe Hname Hrec
    iapply (withBornWriteB_sep γf key _).2
    iframe Hv Hfree
  iExactEq Hlive; rfl

/-- I-S, I-B, I-L. Carry a taken ticket through the live install. Choose
the replacement names once, before the rename. The same file predicates
connect the rename to newFileM and its result to the SetBackend update.
The backend lock and hook predicates remain parameters of the caller. -/
theorem selectedStore_install [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (hW : ∀ a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (ρ0 : GName) (g : DataGB) (hg : gnAtB g γf)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (hlive : Robust.dbLive D)
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let path := config.backendPathOf c.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ bootClosed g.γb -∗ floorNz γf -∗ dghostVar π.wr (DFrac.own 1) false -∗
      □ WLb L γf (uint.nat j) -∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) -∗
      withBornWriteB γf key (selectedTakenAt false c img eqD L γd γf (WLb L γf) old J j D ρ0 γ key) -∗
      |==> ∃ (γt γc ρ gic gout : GName) (Qr : Ino → IProp GF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp GF),
        ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf c.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd c γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF)
            (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
            (ψ : ApplyPhys) (Lk : TLink GF) (s : ApplyState),
          applyRegd γ -∗ inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd c γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              withBornWriteB γf key (selectedActiveAt c img eqD L γd γf (WLb L γf) γB i j (γ.withPh (futPhys π γB)) ρ key) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf (WLb L γf) k))) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path E
  iintro #Hcl #Hnz Hwr #Hwl Hconf Htk
  icases selectedStore_renStep c img eqD WLb L γd γf ρ0 γ j J old D γo F
    (config.snapDirOf c.dd) rfl hlive hImg key $$ [$Htk $Hconf $Hwl] with ⟨%g0, %hg0, #Hs, #Hmem, Hren⟩
  have eg := gnAtB_agree hg0 hg
  subst g0
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ, Hl⟩
  imod tokQ_alloc_cell L with ⟨%γt, Ht, Hbind⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D)) with ⟨%γc, Hcap, -⟩
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hic⟩
  imod saved_pred_alloc (GF := GF) (pendingOut ρ γc) DFrac.discard DFrac.valid_discard with ⟨%gout, #Hout⟩
  let u := uint.nat j
  let Qr := fun i => iprop(withBornWriteB γf key (selectedTakenAt true c img eqD L γd γf (WLb L γf) old J j D ρ0 γ key) ∗
      bornInstallReceipt c L γd j ∗ F i)
  let Qu := selectedOpenQu L g γf (WLb L γf) γt γc ρ ρ0 γ J u key
  let Qo := selectedOpenQo L g γf (WLb L γf) γt γc ρ ρ0 γ J u path key
  imodintro
  iexists γt, γc, ρ, gic, gout, Qr, Qu, Qo
  isplitr
  · ipureintro
    exact selectedOpenQo_retired L g γf (WLb L γf) γt γc ρ ρ0 γ J u path key
  isplitl [Hren]; · iExactEq Hren; rfl
  isplitl [Hl Hwr Ht Hcap]
  · iintro %is Hfile Hlc %P %W %Pk
    iapply selectedStore_open c img eqD L γd γf (WLb L γf) hW g hg γ π old J j D hlive hImg
      ρ0 γt γc ρ gic gout F is P W Pk key $$ Hs Hcl Hnz [Hl] Hwr Ht Hcap Hic Hout Hfile Hlc
    iunfold srvLive; iexact Hl
  iintro %i %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %s Hreg Hi Hopen Hst
  ihave Hres := selectedStore_swap c img eqD L γd γf (WLb L γf) g hg j J γt γc ρ ρ0 gic gout γ π
    ψ Lk s i γB P W Pk Pkh Pr Hk key $$ Hs Hmem Hbind Hreg Hi Hopen Hst
  iExactEq Hres; rfl

end modeSel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
