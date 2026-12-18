/-
What the backend's constructor (`New`, `newBackend`) takes and gives. Lean-first (no Rocq
counterpart); 2026-10-17, branch `construct`.

- `hooksOk P W Pk h`: the hooks' contract of the configuration's hooks `h`, for every backend
  made with the parameters `P` and the batch lock's resources `W γ`, `Pk γ` (functions of the
  backend's ghost names: the server's hooks' resource names the backend's `hkOwn`), given the
  backend later (`▷ isBackend`, as `isBackend_of_hooks` takes it). A nil `h` meets it
  (`hooksOk_nil`).
- `newPost γ P W Pk b D`: what the constructor gives: the backend (`isBackend`), its stop
  channels (`isStopChans`, for `Close`), the clients' whole open token, the clients' half of the
  readers' view (of bbolt's data `D`, no buffered writes), the post-lock hook's clients' half
  (nil), the write-back tokens (`wbInit`: all the model provides), (D22, 2026-10-23) the client's
  half of the tracked buckets (`rbOwn`, at `D`'s) and a reader's token for each of `readTx.mu`'s
  reader slots.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DbOpts
public import Proof.os.SharedAu
public import Spec.os.OpenFileS
public import Spec.go_etcd_io.bbolt.ApiOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

-- `wbInit` is `InvBackend`'s (D67 step 2: `hkcLaw` names it).

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The hooks' contract of `h` for every backend made with `P`, `W`, `Pk`, given the backend
later (persistent). (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`"; I-B,
I-L) At the lock's view-indexed resource `Pr γ` and the hook's certificate `Hk γ` (functions of the backend's names, as
`W`, `Pk`; defaults trivial: the contract before). -/
def hooksOk (P : BParams) (W Pk : BNames → IProp GF) (h : GoInterface)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (γ : BNames) (b t : Loc), ▷ isBackend γ P (W γ) (Pk γ) b (Pr γ) -∗
    bF go!"batchTx" b ↦□ t -∗ hooksSpec γ P (Pk γ) b t h (Pr γ) (Hk γ))

instance hooksOk_persistent (P : BParams) (W Pk : BNames → IProp GF) (h : GoInterface)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    Persistent (hooksOk P W Pk h Pr Hk) := by
  unfold hooksOk; infer_instance

/-- **What the constructor gives** for the backend `b` over bbolt's data `D`, its ghost names
`γ` (the clients' whole view with the read buffer known clean, `bViewC … true`: the restore
plan's R5a). -/
def newPost (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (b : Loc) (D : Data) :
    IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b ∗ isStopChans γ P (W γ) (Pk γ) b ∗ bOpen γ 1 ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗ ownToks γ.wb wbInit ∗
    rbOwn γ (rbData P D) ∗ ([∗list] _x ∈ List.replicate rdSlotsN (), rdTok γ P b) ∗
    -- (the backend-compaction stage, Draft round 2) the creator's part of the deletable keys
    dlInit γ ∗
    -- (the compaction keys' tracked absence, 2026-10-29; question 4) the client's half of their
    -- flag and the bit of their values
    fkCl γ P D ∗
    -- (question 5's wiring, Q5-2, 2026-10-29) the safe-range slot (one reader's slot of
    -- `safeRangeDeleteMu`, from its zero value): what the compaction job's
    -- `LockForSafeRangeDelete` takes
    srSlot γ b)

end preds

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A fresh backend's payment rights** (D22 receiver epochs, S8a, 2026-10-24): every write-back
token and the clients' whole open token, which the constructor gives (`newPost`). Whoever holds
them knows no commit can run the backend's hooks (`hook_fresh_false`): every commit is paid by one
of them (`payIn`). -/
def bFresh (γ : BNames) : IProp GF := iprop(ownToks γ.wb wbInit ∗ bOpen γ 1)

/-- (I-B; D67 step 1b, ledger 3a9d5e67cd4) **A fresh-names update that reads nothing of the committed hook keys**
gives `New`'s: the client's half (`hkcOwn`) kept in an invariant of the opener's, the law from it (`hkcLaw_inv`). -/
theorem fresh_hkc {ι : Type} (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (M : ι → BNames → IProp GF) :
    (∀ (i : ι) (γ : BNames), hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗ M i γ) ⊢
      (∀ (i : ι) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ M i γ ∗ hkcLaw γ P (W γ) (Pk γ)) := by
  iintro Hmk %i %γ ⟨Hk, Hc, Hf⟩
  imod hkcLaw_inv γ P (W γ) (Pk γ) (hkData P D) $$ Hc with #Hl
  imod Hmk $$ %i %γ [$Hk $Hf] with ⟨HW, HPk, HK, HM⟩
  imodintro
  iframe HW HPk HK HM Hl

/-- (backend-il item (i), ledger 2026-12-12) `fresh_hkc` for the opener's update at `Pr`, `Hk` (`kbIcMR` and `Pr`'s
initial resource): the committed hook keys' half kept in an invariant of the opener's. -/
theorem fresh_hkcR (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (M : Fs.Ino → BMode hlc GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
        kbIcMR P W Pk (M i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D)) ⊢
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (M i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) := by
  iintro Hmk
  ihave Hmk := fresh_hkc P D W Pk K (fun i0 γ => iprop(kbIcMR P W Pk (M i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D)))
    $$ Hmk
  iintro %i0 %γ Hin
  imod Hmk $$ %i0 %γ Hin with ⟨HW, HPk, HK, ⟨HM, HPr⟩, Hl⟩
  imodintro
  iframe HW HPk HK HM HPr Hl

/-- (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`") **A fresh-names update at
the trivial `Pr` and `Hk`** gives the one `New`'s spec takes (`kbIcMR`, with `Pr`'s initial `True`). -/
theorem fresh_R {ι : Type} (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (M : ι → BMode hlc GF) :
    (∀ (i : ι) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcM P W Pk (M i) γ ∗ hkcLaw γ P (W γ) (Pk γ)) ⊢
      (∀ (i : ι) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (M i) γ D (fun _ => iprop(True)) (fun _ => iprop(True)) ∗
        iprop(True) ∗ hkcLaw γ P (W γ) (Pk γ)) := by
  iintro Hmk %i %γ Hin
  imod Hmk $$ %i %γ Hin with ⟨HW, HPk, HK, HM, Hl⟩
  ihave HM := kbIcM_R P W Pk (M i) γ D (fun _ => iprop(True)) (fun _ => iprop(True)) $$ HM
  imodintro
  iframe HW HPk HK Hl HM

/-- **No hook runs on a fresh backend** (D22 receiver epochs, S8a, 2026-10-24): a commit's payment
(`payIn`) under the batch lock refutes the fresh backend's payment rights. A write-back token is
one too many (`bgOk`: the read buffer's version, the tokens out and the paid commits stay below
`2 ^ 62 = wbInit + 1`); a write-back since the backend was made (the `run` goroutine's commit,
`Unlock`'s) raised the version past 0 (`w ≤ ver`); a stop holds the clients' half of the open
token. -/
theorem hook_fresh_false (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (stop : Bool)
    (m u : Nat) :
    batchLocked (GF := GF) γ P b st ∗ payIn γ st stop m u ∗ ownToks γ.wb wbInit ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half) false ⊢ False := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt
  iintro ⟨Hl, Hpay, Htoks, Hop⟩
  icases Hl with ⟨%t, %db, -, -, -, ⟨-, %n, %w, %u0, -, Ha, Hmo, -, -, -, -, -, %Hbg⟩, -⟩
  icombine Ha Htoks gives %Hle
  have h1 := Hbg.1
  have hwv := Hbg.2.2.2.2.2.2.2.2.2
  have hv0 : 0 ≤ uint.Z st.R.ver := by word
  have hwi : wbInit = 2 ^ 62 - 1 := rfl
  iunfold payIn at Hpay
  cases stop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      iunfold wbTok at Hpay
      icombine Htoks Hpay as Ht
      icombine Ha Ht gives %Hle2
      exfalso
      omega
    by_cases hm1 : m = 1
    · rw [if_neg hm0, if_pos hm1]
      icases Hpay with ⟨-, #Hlb⟩
      ihave %Hlw := monoNatLbOwn_valid γ.wbc 1 w (u + 1) $$ Hmo Hlb
      exfalso
      omega
    · rw [if_neg hm0, if_neg hm1]
      icases Hpay with ⟨-, #Hlb⟩
      ihave %Hlw := monoNatLbOwn_valid γ.wbc 1 w 1 $$ Hmo Hlb
      exfalso
      omega
  · simp only [↓reduceIte]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      icases Hpay with ⟨Hp1, Hp2⟩
      icombine Hp1 Hop as Hf
      icombine Hf Hp2 gives %Hv2
      exfalso
      have := DFrac.valid_own_op Hv2.1
      exact absurd this (by simp)
    · -- (#92 landing 2a) a keep-open stop: a write-back token too many
      rw [if_neg hm0]
      iunfold wbTok at Hpay
      icombine Htoks Hpay as Ht
      icombine Ha Ht gives %Hle2
      exfalso
      omega

/-- `hook_fresh_false` with the payment rights of any backend with the same write-back and open
names. -/
theorem hook_bFresh_false (γ γ' : BNames) (P : BParams) (b : Loc) (st : BSess) (stop : Bool)
    (m u : Nat) (hwb : γ'.wb = γ.wb) (hopn : γ'.opn = γ.opn) :
    batchLocked (GF := GF) γ P b st ∗ payIn γ st stop m u ∗ bFresh γ' ⊢ False := by
  unfold bFresh bOpen
  iintro ⟨Hl, Hpay, Htoks, Hop, -⟩
  ihave Htoks : ownToks γ.wb wbInit $$ [Htoks]
  · rw [← hwb]; iexact Htoks
  ihave Hop : dghostVar γ.opn (DFrac.own (1 : Qp).half) false $$ [Hop]
  · rw [← hopn]; iexact Hop
  iapply hook_fresh_false γ P b st stop m u $$ [$Hl $Hpay $Htoks $Hop]

end fresh

section preds2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The backend `b`'s hooks are `h`** (persistent; 2026-11-02, the user's approval, branch
`snap-window`): its `hooks` field, set once by `New` from `BackendConfig.Hooks` (`backend.go`:
`b.hooks = bcfg.Hooks`) and never written again. What the merged snapshot's window needs to know
the commit runs the server's `BackendHooks` (`isBackendNH`, from `isBackend` with it). -/
def hooksAt (b : Loc) (h : GoInterface) : IProp GF := iprop(bF go!"hooks" b ↦□ h)

instance hooksAt_persistent (b : Loc) (h : GoInterface) : Persistent (hooksAt (GF := GF) b h) := by
  unfold hooksAt; infer_instance

/-- (G1 (β)) **`newPostK` at the backend's mode tag `t`**: its stop channels at `t` (`isStopChansM`). The
plain constructor's `newPostK` is the tag `none`'s (`newPostK_eq`); the crash-mode one's is `some i0`. 
(D11 (b) layer 2, ledger 2026-12-11, the constructor-chain amendment) The backend at its hooks' held resources, `Pk` and
`True` (`isBackendS`, from `isBackendS_of_hooks`): the developer's invariant that the pre-commit hook hands the lock's
resource back whole, so that a commit request served by the hooks (`commitReq … Pk iprop(True)`) names this backend. -/
def newPostKM (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the lock's `Pr` and the hook's certificate `Hk`
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwn γ (rbData P D) ∗ ([∗list] _x ∈ List.replicate rdSlotsN (), rdTok γ P b) ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    -- (claim tie step 4, G1(a) part 2, ledger 2026-12-08) the client's half of the open-value keys' flag, at `0`,
    -- with the open's record
    okCl γ P D)

/-- **What the constructor gives, the fresh backend's payment rights traded** (D22 receiver epochs,
S8a, 2026-10-24): `newPost` with the creator's batch-lock step having taken `bFresh γ` (every
write-back token and the clients' whole open token) and given `K γ` in its place. A creator that
keeps them takes `K := bFresh` (`newPost_of_K`); `applySnapshot` deposits them with the apply
protocol until the new backend becomes current, so that no hook can run on it before
(`hook_fresh_false`).
(The bounds gate, 2026-11-29: it is `newPostKM` at the tag `none`, `isStopChansM … none` being
`isStopChans`, so the body and its stock of `rdSlotsN` reader slots are written once.) -/
def newPostK (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) :
    IProp GF :=
  newPostKM γ P W Pk K b D none

theorem newPostK_eq (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) :
    newPostK (GF := GF) γ P W Pk K b D = newPostKM γ P W Pk K b D none := rfl

/-- (I-B, W06) **`newPostKM` preserving idle tracked-bucket ownership (`rbOwnIn`)**: exact twin of
`newPostKM` keeping `rbOwnIn γ (fun _ => True) (rbData P D)` before weakening to `rbOwn` via
`rbOwnIn_part` (`newPostKMIn_to_KM`), so restart callers can build `bootBackendNewIn` for
`C12ReadTxReal` without modifying `newPostKM` or `newPostK`. -/
def newPostKMIn (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwnIn γ (fun _ => True) (rbData P D) ∗ ([∗list] _x ∈ List.replicate rdSlotsN (), rdTok γ P b) ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    okCl γ P D)

theorem newPostKMIn_to_KM (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) :
    newPostKMIn (GF := GF) γ P W Pk K b D t Pr Hk ⊢ newPostKM γ P W Pk K b D t Pr Hk := by
  unfold newPostKMIn newPostKM
  iintro ⟨H1, H2, H3, H4, H5, H6, H7⟩
  iframe H1 H2 H3 H4 H5 H7
  unfold rbOwn
  iapply rbOwnIn_part
  iexact H6

/-- (G1 (β), the crash-mode `New`) **The record's handoff** from bbolt's `Open` to the backend's commit
invariant: bbolt's crash record of the new database `γd`, file `i0`, at `(D, D)`, with the client's payload,
from `Open`'s commit point (where its update allocates this invariant, inside `Open.spec`'s `COMM` at the holder `inv`) until
`New` moves both into its commit invariant (`cmt_alloc_crash`); then the handoff's token `gh` with the forward link
to that commit invariant (`cmtInvKcH` at some `γ` with `γ.db = γd`). Recovery needs the last durable
record independently of the hook predicate, so this link hides `Pkh` together with `Hk` and `Pr`. (B4-R route R, 2026-12-05) Or the crashed side
`crashed ∗ token γt`, where the generation's crash handler (`bkRecAt_crash`) closes it after taking the record. So
the record is never in a local frame, and from the commit point on a crash finds it through this invariant.
(#92 landing 2b-1, 2026-12-18; 2b-2 stage 1) The forward link also says that the opener's quarter of the moved
generation's file is parked at `i0` against the mode's token name `gq` (`inoPark γ.db i0 gq`), so that a crash, the
token held, agrees the moved record's file with `i0` (`bkRecAt_crash`, `inoPark_agree`). -/
def recInv (γd : DBNames) (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (gh : GName) (P : BParams)
    (W Pk : BNames → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName) :
    IProp GF :=
  inv (bN.@"rec") iprop((dbCrashKeepR γd i0 D D ∗ KB D D) ∨
    -- (backend-il item (i), ledger 2026-12-12) at the opener's `Hk` and `Pr`, whatever they are
    (ghostVar gh 1 () ∗ ∃ (γ : BNames) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
        (Pkh : IProp GF), ⌜γ.db.ns = γd.ns⌝ ∗ cmtInvKcH γ P (W γ) (Pk γ) Pkh Pr KB IC Out gic gout γt Hk ∗
        inoPark γ.db i0 gq) ∨
    (crashed ∗ token γt))

instance recInv_persistent (γd : DBNames) (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF)
    (gh : GName) (P : BParams) (W Pk : BNames → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) :
    Persistent (recInv (GF := GF) γd i0 D KB gh P W Pk IC Out gic gout γt gq) := by
  unfold recInv; infer_instance

/-- (B4-R route R, 2026-12-05) **The crash-mode open's record, from bbolt's commit point on** (persistent): the
handoff invariant of some database. What the crash-mode `newFileM`'s update commits with (in place of `⌜True⌝`),
so that a caller lending the file from a keep can put this back in its place; with the crashed side's token, a crash
finds the record or the commit invariant it moved to (`bkRecAt_crash`). -/
def bkRecAt (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (P : BParams) (W Pk : BNames → IProp GF) : IProp GF :=
  iprop(∃ (γd : DBNames) (gh : GName), recInv γd i0 D KB gh P W Pk IC Out gic gout γt gq)

instance bkRecAt_persistent (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt gq : GName) (P : BParams) (W Pk : BNames → IProp GF) :
    Persistent (bkRecAt (GF := GF) i0 D KB IC Out gic gout γt gq P W Pk) := by
  unfold bkRecAt; infer_instance

omit package_sem in
/-- The parked quarter's namespace is outside the commit invariant's (`bkRecAt_crash` opens it inside). -/
theorem inoMN_sub_cmt : (↑inoMN : CoPset) ⊆ (⊤ \ ↑cmtN : CoPset) := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint bN (show ("inom" : String) ≠ "cmt" by decide) x ⟨hx, h'⟩⟩

omit package_sem in
/-- (#92 landing 2b-2 stage 1) The parked quarter's namespace inside a mask with the commit invariant opened. -/
theorem inoMN_sub_diff_cmt (E : CoPset) (hR : (↑inoMN : CoPset) ⊆ E) : (↑inoMN : CoPset) ⊆ E \ ↑cmtN := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨hR x hx, fun h' => ndot_ne_disjoint bN (show ("inom" : String) ≠ "cmt" by decide) x ⟨hx, h'⟩⟩

/-- (B4-R route R, 2026-12-05) **The crash law of the open's record**: at a crash (`crashed`), the record's
handoff and the crashed side's token give bbolt's crash record with the payload (the handoff not yet moved, or the
backend running or stopped before `Close`), or, after the crash-mode `Close`, the durable file with the payload
(`memberBackend_law_KeepB`'s first phase, from the handoff instead of the commit invariant). Both invariants are
closed on their crashed sides (the commit invariant's with the token, the handoff's on its forward link).
(#92 landing 2b-1; 2b-2 stage 1) The record in the commit invariant is at the generation's current file, which the
forward link's parked quarter agrees with `i0`, the opener's token `gq` held (`inoPark_agree`), given back. -/
theorem bkRecAt_crash (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt gq : GName) (P : BParams) (W Pk : BNames → IProp GF) :
    bkRecAt i0 D KB IC Out gic gout γt gq P W Pk ∗ token γt ∗ token gq ∗ crashed ∗ £ 1 ∗ £ 1 ⊢
      |={⊤}=> token gq ∗ ((∃ (γd : DBNames) (Dl Dn : Data), dbCrashKeepR γd i0 Dl Dn ∗ KB Dl Dn) ∨
        (∃ Dl Dn : Data, dbFileDurC i0 Dn ∗ KB Dl Dn)) := by
  unfold bkRecAt
  iintro ⟨⟨%γd, %gh, #Hri⟩, Htok, Hq, #Hcr, Hlc1, Hlc2⟩
  iunfold recInv at Hri
  iinv Hri with Hb Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hb with Hb
  icases Hb with (⟨Hrec, HK⟩ | ⟨Hgh, %γ, %Hkx, %Prx, %Pkh, %hγ, #Hinv, #Htag⟩ | ⟨-, Ht⟩)
  · imod Hclose $$ [Htok] with -
    · inext; iright; iright; iframe Hcr Htok
    imodintro
    iframe Hq
    ileft
    iexists γd, D, D
    iframe Hrec HK
  · imod Hclose $$ [Hgh] with -
    · inext; iright; ileft; iframe Hgh; iexists γ, Hkx, Prx, Pkh; iframe Hinv Htag; ipureintro; exact hγ
    iunfold cmtInvKcH at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
    iinv Hci with Hb Hclose2
    imod lc_fupd_elim_later $$ Hlc2 Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    iunfold cmtBodyLast at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -, -⟩ |
      ⟨-, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod inoPark_agree γ.db i0 gq _ i _ inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨Hq, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iframe Hq
      ileft
      icases dbCrashKeep_R γ.db i0 Dl Dc $$ Hrec with ⟨%γr, Hrec, -⟩
      iexists γr, Dl, Dc
      iframe Hrec HK
    · imod inoPark_agree γ.db i0 gq _ i _ inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨Hq, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iframe Hq
      ileft
      icases dbCrashKeep_R γ.db i0 Dl Dn $$ Hrec with ⟨%γr, Hrec, -⟩
      iexists γr, Dl, Dn
      iframe Hrec HK
    · imod inoPark_agree γ.db i0 gq _ i _ inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨Hq, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iframe Hq
      iright
      iexists Dl, Dn
      iframe Hfd HK
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  · iexfalso
    iapply token_exclusive γt $$ Htok Ht

/-- (#92 landing 2b-2 stage 1) **`bkRecAt_crash` for a mode whose exchange token is its crashed-side token**
(`gq = γt`: the born store's opens, m1's `openSeedMd`, which no swap reaches in stage 1): the one token agrees the moved
record's file (`inoPark_agree`) before it closes the crashed side. -/
theorem bkRecAt_crash_self (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout γt : GName) (P : BParams) (W Pk : BNames → IProp GF) :
    bkRecAt i0 D KB IC Out gic gout γt γt P W Pk ∗ token γt ∗ crashed ∗ £ 1 ∗ £ 1 ⊢
      |={⊤}=> ((∃ (γd : DBNames) (Dl Dn : Data), dbCrashKeepR γd i0 Dl Dn ∗ KB Dl Dn) ∨
        (∃ Dl Dn : Data, dbFileDurC i0 Dn ∗ KB Dl Dn)) := by
  unfold bkRecAt
  iintro ⟨⟨%γd, %gh, #Hri⟩, Htok, #Hcr, Hlc1, Hlc2⟩
  iunfold recInv at Hri
  iinv Hri with Hb Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hb with Hb
  icases Hb with (⟨Hrec, HK⟩ | ⟨Hgh, %γ, %Hkx, %Prx, %Pkh, %hγ, #Hinv, #Htag⟩ | ⟨-, Ht⟩)
  · imod Hclose $$ [Htok] with -
    · inext; iright; iright; iframe Hcr Htok
    imodintro
    ileft
    iexists γd, D, D
    iframe Hrec HK
  · imod Hclose $$ [Hgh] with -
    · inext; iright; ileft; iframe Hgh; iexists γ, Hkx, Prx, Pkh; iframe Hinv Htag; ipureintro; exact hγ
    iunfold cmtInvKcH at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
    iinv Hci with Hb Hclose2
    imod lc_fupd_elim_later $$ Hlc2 Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    iunfold cmtBodyLast at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -, -⟩ |
      ⟨-, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod inoPark_agree γ.db i0 γt _ i _ inoMN_sub_cmt $$ [$Htag $Htok $Hi] with ⟨Htok, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      icases dbCrashKeep_R γ.db i0 Dl Dc $$ Hrec with ⟨%γr, Hrec, -⟩
      iexists γr, Dl, Dc
      iframe Hrec HK
    · imod inoPark_agree γ.db i0 γt _ i _ inoMN_sub_cmt $$ [$Htag $Htok $Hi] with ⟨Htok, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      icases dbCrashKeep_R γ.db i0 Dl Dn $$ Hrec with ⟨%γr, Hrec, -⟩
      iexists γr, Dl, Dn
      iframe Hrec HK
    · imod inoPark_agree γ.db i0 γt _ i _ inoMN_sub_cmt $$ [$Htag $Htok $Hi] with ⟨Htok, -, %hi⟩
      subst i
      imod Hclose2 $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe Hfd HK
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  · iexfalso
    iapply token_exclusive γt $$ Htok Ht

/-- (hNS H7, N4 T4 rev. 2, etcd-grove-03 #84 7515997593; ledger "hNS H7 N4 T4 rev. 2") **The crash-mode open's record
and its crashed side's token**, the mode's other names hidden (only the payload `KB` and the token's name `γt`
visible): what the first start's opened `db` row (`dbOpenF`) keeps from the open's commit point to the backend's move. -/
def bkRecTok (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (γt gq : GName) : IProp GF :=
  iprop(∃ (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (P : BParams)
      (W Pk : BNames → IProp GF), bkRecAt i0 D KB IC Out gic gout γt gq P W Pk ∗ token γt ∗ token gq)

/-- (hNS H7, N4 T4 rev. 2) **`bkRecTok`'s crash law** (`bkRecAt_crash`'s): bbolt's crash record with the payload, or
the durable file the crash-mode `Close` left with the payload. -/
theorem bkRecTok_crash (i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) (γt gq : GName) :
    bkRecTok i0 D KB γt gq ∗ crashed ∗ £ 1 ∗ £ 1 ⊢
      |={⊤}=> token gq ∗ ((∃ (γd : DBNames) (Dl Dn : Data), dbCrashKeepR γd i0 Dl Dn ∗ KB Dl Dn) ∨
        (∃ Dl Dn : Data, dbFileDurC i0 Dn ∗ KB Dl Dn)) := by
  unfold bkRecTok
  iintro ⟨⟨%IC, %Out, %gic, %gout, %P, %W, %Pk, #Hr, Htok, Hq⟩, #Hcr, Hlc1, Hlc2⟩
  iapply bkRecAt_crash i0 D KB IC Out gic gout γt gq P W Pk
  iframe Hr Htok Hq Hcr Hlc1 Hlc2

/-- (T1, B4-R R4 point 3, gap 1, decided by etcd-grove-03 #50 7438529639, 2026-12-05) **The take**: after the
crash-mode `Close` (its witness `recClosedAt γ D`, B1 2026-12-09: at the data `D` it closed), the holder of the crashed
side's token takes the durable file `Close` left and the payload out of the commit invariant, at `D`, leaving the token
in the taken arm (`bStopped γ ∗ recClosedAt γ D ∗ token γt`), so that a later crash finds them wherever the taker put
them. The witness refutes the running side (`recTokF`) and the stopped side before `Close` (`recTok`), and fixes the
closed side's data (`recClosedAt_agree`); the token refutes the taken arm; `notCrashed` the crashed side.
(#92 landing 2b-1, 2026-12-18; 2b-2 stage 1) The closed file is the generation's current file, with the commit
invariant's quarter of it (`inoCur γ.db ¼`), which the take gives too (the untake puts it back); a resource `A`
of the taker's that agrees any quarter of the current file with `i` (`hA`: the opener's share `inoHold`,
`cmtKc_takeAt`, or its token with the parked quarter, `cmtKc_takeTok`) fixes the file, kept. -/
theorem cmtKc_takeAtA (γ : BNames) (P : BParams) (W Pk : IProp GF) (A : IProp GF) (i : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (D : Data)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hE : (↑cmtN : CoPset) ⊆ E)
    (hA : ∀ j : Fs.Ino, A ∗ inoCur γ.db (1 : Qp).half.half j ⊢
      |={E}=> A ∗ inoCur γ.db (1 : Qp).half.half j ∗ ⌜j = i⌝) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ A ∗ recClosedAt γ D ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ A ∗ inoCur γ.db (1 : Qp).half.half i ∗
        ∃ Dl : Data, dbFileDurC i D ∗ KB Dl D := by
  iintro ⟨#Hinv, Hmv, #Hra, Htok, Hnc⟩
  ihave #Hrc := recClosed_of_at γ D $$ Hra
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i', -, -, -, -, -, -, >Hct⟩ | ⟨>#Hst, Hb⟩)
  · iexfalso
    iapply recTokF_recClosed γ
    iframe Hct Hrc
  icases Hb with (⟨%Dl, %Dn, %i', -, -, -, >Hct⟩ | ⟨%Dn, >#Hra', Hb⟩)
  · iexfalso
    iapply recTok_recClosed γ
    iframe Hct Hrc
  ihave %hDn := recClosedAt_agree γ Dn D $$ [Hra' Hra]
  · iframe Hra' Hra
  subst hDn
  icases Hb with (⟨%Dl, %i', >Hq, >Hfd, HK⟩ | >Ht)
  rotate_left
  · iexfalso
    iapply token_exclusive γt $$ Htok Ht
  haveI := hKBt Dl Dn
  icases HK with >HK
  imod Hclose $$ [Htok] with -
  · inext
    ileft
    iunfold cmtBodyLast
    iright
    iframe Hst
    iright
    iexists Dn
    iframe Hra
    iright
    iexact Htok
  imod (hA i') $$ [$Hmv $Hq] with ⟨Hmv, Hq, %hi⟩
  subst i'
  imodintro
  iframe Hnc Hst Hmv Hq
  iexists Dl
  iframe Hfd HK

/-- **The take at some closed data** (`cmtKc_takeAtA` at the data `Close` recorded): the file and payload at `Dn`,
with the witness `recClosedAt γ Dn` that the untake needs. -/
theorem cmtKc_takeA (γ : BNames) (P : BParams) (W Pk : IProp GF) (A : IProp GF) (i : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (hE : (↑cmtN : CoPset) ⊆ E)
    (hA : ∀ j : Fs.Ino, A ∗ inoCur γ.db (1 : Qp).half.half j ⊢
      |={E}=> A ∗ inoCur γ.db (1 : Qp).half.half j ∗ ⌜j = i⌝) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ A ∗ recClosed γ ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ A ∗ inoCur γ.db (1 : Qp).half.half i ∗
        ∃ Dl Dn : Data, dbFileDurC i Dn ∗ KB Dl Dn ∗ recClosedAt γ Dn := by
  iintro ⟨#Hinv, Hmv, #Hrc, Htok, Hnc⟩
  iunfold recClosed at Hrc
  icases Hrc with ⟨%Dn, #Hra⟩
  imod cmtKc_takeAtA γ P W Pk A i KB IC Out gic gout γt E Dn hKBt hE hA $$ [$Hinv $Hmv $Hra $Htok $Hnc]
    with ⟨Hnc, #Hst, Hmv, Hq, %Dl, Hfd, HK⟩
  imodintro
  iframe Hnc Hst Hmv Hq
  iexists Dl, Dn
  iframe Hfd HK Hra

/-- (#92 landing 2b-2 stage 1) **The take by the opener's share** (`cmtKc_takeAtA` at `inoHold γ.db i0 gq i`,
`inoHold_agree`): the file at the holder's file `i`, the share given back. -/
theorem cmtKc_takeAt (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (D : Data)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hE : (↑cmtN : CoPset) ⊆ E) (hR : (↑inoMN : CoPset) ⊆ E) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ inoHold γ.db i0 gq i ∗ recClosedAt γ D ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ inoHold γ.db i0 gq i ∗ inoCur γ.db (1 : Qp).half.half i ∗
        ∃ Dl : Data, dbFileDurC i D ∗ KB Dl D :=
  cmtKc_takeAtA γ P W Pk _ i KB IC Out gic gout γt E D hKBt hE
    (fun j => inoHold_agree γ.db i0 gq i _ j E hR)

/-- (#92 landing 2b-2 stage 1) **The take by the opener's share at some closed data** (`cmtKc_takeA` at
`inoHold γ.db i0 gq i`). -/
theorem cmtKc_take (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (hE : (↑cmtN : CoPset) ⊆ E) (hR : (↑inoMN : CoPset) ⊆ E) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ inoHold γ.db i0 gq i ∗ recClosed γ ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ inoHold γ.db i0 gq i ∗ inoCur γ.db (1 : Qp).half.half i ∗
        ∃ Dl Dn : Data, dbFileDurC i Dn ∗ KB Dl Dn ∗ recClosedAt γ Dn :=
  cmtKc_takeA γ P W Pk _ i KB IC Out gic gout γt E hKBt hE
    (fun j => inoHold_agree γ.db i0 gq i _ j E hR)

/-- (#92 landing 2b-2 stage 1) **The take by the opener's token** (`cmtKc_takeA` at the parked quarter and the token
`gq`, `inoPark_agree`: the form of a holder that keeps the token in a store, the server's rows and m1's body): the file
at the opened file `i0`, the token given back. -/
theorem cmtKc_takeTok (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (gq : GName)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (hE : (↑cmtN : CoPset) ⊆ E) (hR : (↑inoMN : CoPset) ⊆ E) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ (inoPark γ.db i0 gq ∗ token gq) ∗ recClosed γ ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ (inoPark γ.db i0 gq ∗ token gq) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗
        ∃ Dl Dn : Data, dbFileDurC i0 Dn ∗ KB Dl Dn ∗ recClosedAt γ Dn :=
  cmtKc_takeA γ P W Pk _ i0 KB IC Out gic gout γt E hKBt hE
    (fun j => by
      iintro ⟨⟨#Hp, Ht⟩, Hj⟩
      imod inoPark_agree γ.db i0 gq _ j E hR $$ [$Hp $Ht $Hj] with ⟨Ht, Hj, %h⟩
      imodintro
      iframe Hp Ht Hj
      ipureintro; exact h)

/-- (#92 landing 2b-2 stage 1) `cmtKc_takeTok` at the data `D` `Close` recorded. -/
theorem cmtKc_takeAtTok (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (gq : GName)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (D : Data)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hE : (↑cmtN : CoPset) ⊆ E) (hR : (↑inoMN : CoPset) ⊆ E) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ (inoPark γ.db i0 gq ∗ token gq) ∗ recClosedAt γ D ∗ token γt ∗
      notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ (inoPark γ.db i0 gq ∗ token gq) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗
        ∃ Dl : Data, dbFileDurC i0 D ∗ KB Dl D :=
  cmtKc_takeAtA γ P W Pk _ i0 KB IC Out gic gout γt E D hKBt hE
    (fun j => by
      iintro ⟨⟨#Hp, Ht⟩, Hj⟩
      imod inoPark_agree γ.db i0 gq _ j E hR $$ [$Hp $Ht $Hj] with ⟨Ht, Hj, %h⟩
      imodintro
      iframe Hp Ht Hj
      ipureintro; exact h)

/-- (B4-R R4 step 4, 2026-12-05) Two settled crash-mode files at one inode: impossible, the file system present (each
holds the inode's whole meta). -/
theorem dbFileDurC_excl (i0 : Fs.Ino) (D1 D2 : Data) (hfs : ∃ c, theFs GF = some c) :
    dbFileDurC (GF := GF) i0 D1 ∗ dbFileDurC i0 D2 ⊢ False := by
  obtain ⟨⟨S, ok, has, ne⟩, hc⟩ := hfs
  letI := S; letI := ok; letI := has
  unfold dbFileDurC
  simp only [onFs_some hc]
  unfold bbolt.fileHoldsMDurC
  iintro ⟨⟨%m1, %bs1, H1, -⟩, ⟨%m2, %bs2, H2, -⟩⟩
  unfold Fs.osMeta
  icases Fs.gElem_valid_2 _ _ _ _ _ _ _ $$ H1 H2 with %hv
  exfalso
  have := DFrac.valid_own_op hv.1
  simp at this

/-- (B4-R R4 step 4, 2026-12-05) **The take undone** (the lent rename's abort): `notCrashed` reaches the lent update only at
its opening (`osAUncPre` hands it back there), so the update takes at the opening (`cmtKc_take`) and, on an abort, puts
the file and payload back, recovering the token. The witness refutes the running side and the stopped side before
`Close`, the file system present (the row's `⌜∃ c, theFs GF = some c⌝`) the closed side still holding the file
(`dbFileDurC_excl`); on the crashed side (`crashed ∗ token γt`), the content goes back on the stopped side (`bStopped γ`,
`cmtKc_take`'s output). No `notCrashed` needed. (#92 landing 2b-1) With the commit invariant's quarter of the file. -/
theorem cmtKc_untake (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName) (E : CoPset) (Dl Dn : Data)
    (hE : (↑cmtN : CoPset) ⊆ E) (hfs : ∃ c, theFs GF = some c) :
    cmtInvKc γ P W Pk KB IC Out gic gout γt ∗ bStopped γ ∗ recClosedAt γ Dn ∗ inoCur γ.db (1 : Qp).half.half i0 ∗
      dbFileDurC i0 Dn ∗ KB Dl Dn ⊢
      |={E}=> token γt := by
  iintro ⟨#Hinv, #Hst, #Hra, Hq, Hfd, HK⟩
  ihave #Hrc := recClosed_of_at γ Dn $$ Hra
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  icases Hb with (Hb | ⟨-, >Ht⟩)
  rotate_left
  · imod Hclose $$ [Hq Hfd HK] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright
      iframe Hst
      iright
      iexists Dn
      iframe Hra
      ileft
      iexists Dl, i0
      iframe Hq Hfd HK
    imodintro
    iexact Ht
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl', %i', -, -, -, -, -, -, >Hct⟩ | ⟨-, Hb⟩)
  · iexfalso
    iapply recTokF_recClosed γ
    iframe Hct Hrc
  icases Hb with (⟨%Dl', %Dn', %i', -, -, -, >Hct⟩ | ⟨%Dn', -, Hb⟩)
  · iexfalso
    iapply recTok_recClosed γ
    iframe Hct Hrc
  icases Hb with (⟨%Dl', %i', >Hq', >Hfd', -⟩ | >Ht)
  · iexfalso
    ihave %hi := inoCur_agree γ.db _ _ i0 i' $$ [Hq Hq']
    · iframe Hq Hq'
    subst hi
    iapply dbFileDurC_excl i0 Dn Dn' hfs
    iframe Hfd Hfd'
  imod Hclose $$ [Hq Hfd HK] with -
  · inext
    ileft
    iunfold cmtBodyLast
    iright
    iframe Hst
    iright
    iexists Dn
    iframe Hra
    ileft
    iexists Dl, i0
    iframe Hq Hfd HK
  imodintro
  iexact Ht

open Fs in
/-- (B4-R N1, 2026-12-05) **The directory's side of the claim on the name `path` = `d/b`** (`nameAtF` without
the claim `osNames j {b} 1 h` on the entry): the path of the directory `d`, which is the inode `j`, and a share of
its call permission. -/
def nameDirF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (j : Ino) (b : GoString) :
    IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (qc : Qp),
    ⌜path = child d b ∧ NameOk b ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc)

/-- `fkCl` gives the hook values' bit at `hvWInit P D`, keeping `fkCl` (the bit is persistent; the
backend-model predicate stage, part 2). -/
theorem fkCl_hvV_keep (γ : BNames) (P : BParams) (D : Data) :
    fkCl (GF := GF) γ P D ⊢ fkCl γ P D ∗ hvV γ (hvWInit P D) := by
  unfold fkCl
  iintro ⟨Ho, Hd, Hx, #Hv⟩
  iframe Ho Hd Hx Hv
  unfold hvV fkVR
  iexists fkWInit P D, fkInit D, fkVals D
  iexact Hv

/-- **The constructor's post gives the hook values' bit at `hvWInit P D`** (the backend-model
predicate stage, part 2), keeping the post. -/
theorem newPostKM_hvV (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) :
    newPostKM (GF := GF) γ P W Pk K b D t Pr Hk ⊢ newPostKM γ P W Pk K b D t Pr Hk ∗ hvV γ (hvWInit P D) := by
  unfold newPostKM
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, Hfk, H10, H11, H12⟩
  icases fkCl_hvV_keep γ P D $$ Hfk with ⟨Hfk, #Hv⟩
  iframe
  iexact Hv

theorem newPostK_hvV (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) :
    newPostK (GF := GF) γ P W Pk K b D ⊢ newPostK γ P W Pk K b D ∗ hvV γ (hvWInit P D) :=
  newPostKM_hvV γ P W Pk K b D none

/-- (G1 (β), 2026-11-29) **The file a constructor in the mode `md` takes**, at the path `path`:
- plain: the file at `path` holding `D` (`fileHolds`);
- crash mode (`crash i0 KB …`): the database syncing (`noFsync = false`, bbolt's crash-mode `Open` needs it); the
  claim on the name `path` naming the file `i0` (`nameAtF`); the file itself, held in the caller's own invariant
  as a crash leaves bbolt's file of `D` (`fileHoldsMDurCI`, #88 B7′: a settled durable database, or at `D = ∅` one
  a crash in `init` left partly written; what `Open.spec` takes at the holder `inv`), reached through the caller's atomic update, whose commit gives `Qc`
  (bbolt's `Open` takes the file at its commit point) and hands the caller the record's handoff (`bkRecAt`, B4-R
  route R, 2026-12-05: what the caller's invariant holds in the file's place, which a crash consumes), at a mask
  without OsFs's namespaces (B4-R N1: bbolt's crash-mode `Open` lends the name's claim from its update to `os.OpenFile`'s);
  and, inside the same update (B4-R (P1), 2026-12-05: the caller's invariant keeps it until the commit takes it), the
  client's crash payload at `(D, D)`, which goes beside bbolt's crash record in the record's handoff and then the
  backend's commit invariant. (B4-R (C1′), 2026-12-05) The update is an `osAUnc` (each opening takes the
  generation's `notCrashed` and gives it back at once), so that it can open the caller's crash-aware invariant
  (the restart's lent rows, `srvFilesLent`). (B4-R N1, 2026-12-05) The claim on the name
  (`osNames j {b} 1 h`, the entry `b` of the directory `j` naming `i0`) is inside the update, beside the file, and
  comes back to the caller's invariant at the commit (with `bkRecAt`); outside it only the directory's side
  (`nameDirF`), which the constructor gives back (`newOutM`). -/
def newFileM (path : GoString) (noFsync : Bool) (D : Data)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (P : BParams)
    (W Pk : BNames → IProp GF) : BModeF HasLC.hasLC GF → IProp GF
  | .plain => fileHolds path D
  | .crash KB IC Out gic gout γt gq _ _ => iprop(⌜noFsync = false⌝ ∗
      onFs iprop(∃ (j : Fs.Ino) (b : GoString) (N : Fs.NameSet) (h : Fs.NamesH) (qo : Option Qp) (r : Qp),
        ⌜N.Mem b ∧ osCrSplit h b qo r ∧ ∀ J, h.cur !! b ≠ some (.dir J)⌝ ∗
        nameDirF path j b ∗ osCrOwn j N b h qo ∗
        -- the caller's update: its share `r` of the claim and the file as a crash leaves it (`openFileC`: at an
        -- absent name nothing, `D = ∅`), with the payload; committed (first use of the file, or the create) with
        -- the record's handoff at the inode the outcome names
        Fs.osAUnc iprop(Fs.osNames j N (DFrac.own r) h ∗ bbolt.openFileC h b D ∗ KB D D)
          (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno b h x.1 x.2⌝ ∗
            bkRecAt x.2 D KB IC Out gic gout γt gq P W Pk ∗ crOut j N b h (DFrac.own r) x.1))
          Qc ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) ∗
        -- (hNS H7, N4 rev. 2, (b1)) after the open: `Open`'s outcome `oc` (tied to the commit's by the inode), the
        -- caller's part of the claim as it left it, to `Qo` (until 2026-12-09 also the create committed, `ocDur`:
        -- a file's fsync commits no name, fsync(2); the name's durability is `syncBackendDir`'s, after the open)
        (∀ x oc, ⌜crIno b h oc x.2⌝ -∗ Qc x -∗ osCrOutO j N b h qo oc -∗ Qo (oc, x.2))) ∗
      -- (K-15) the payload's step law and the certificate predicate saved at the mode's name `gic`
      kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out)

/-- (G1 (β)) **What a constructor in the mode `md` gives beyond `newPostKM`**: plain, the claim on the file's
name `path` (`bPath`, S5) and the crash laws' token when the database syncs (`dbOpts`, KC-15, 2026-12-02: until
then nothing); in crash mode the
commit invariant holding bbolt's crash record and the payload (`cmtInvKc`, for the opener's keep), the caller's
`Qc`, and the directory's side of the name (`nameDirF`; B4-R N1, 2026-12-05: the claim itself stays in the
caller's invariant, where `newFileM`'s update put it back). (Landing 1, 2026-12-18) And code's quarter of the
generation's file (`inoCur γ.db ¼ i0`; until 2b-1 the path side's half), which `vdb_alloc` gives after bbolt's commit:
the server's crash rows take it from here to rebuild code's share of the path claim (`bPathQ`); the opener's quarter
is parked at `i0` against the mode's token name (`inoPark γ.db i0 gq`, #92 landing 2b-2 stage 1), from which the opener,
with its token, forms its share (`inoHold_init`). -/
def newOutM (path : GoString) (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i0 : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the commit invariant at the opener's `Pr` and `Hk`
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(bPath γ.db path ∗ (⌜noFsync = false⌝ -∗ dbOptsV γ.db))
  | .crash KB IC Out gic gout γt gq _ _ => iprop(cmtInvKc γ P (W γ) (Pk γ) KB IC Out gic gout γt (Hk γ) (Pr γ) ∗
      (∃ oc, Qo (oc, i0)) ∗ onFs iprop(∃ (j : Fs.Ino) (b : GoString), nameDirF path j b) ∗
      inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq)

/-- A successful open retains the exact post-hook predicate in crash mode. -/
def newOutMH (path : GoString) (γ : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i0 : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(bPath γ.db path ∗ (⌜noFsync = false⌝ -∗ dbOptsV γ.db))
  | .crash KB IC Out gic gout γt gq _ _ => iprop(cmtInvKcH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) KB IC Out gic gout γt (Hk γ) ∗
      (∃ oc, Qo (oc, i0)) ∗ onFs iprop(∃ (j : Fs.Ino) (b : GoString), nameDirF path j b) ∗
      inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq)

/-- The constructor's post with the payment rights kept is `newPost`. -/
theorem newPost_of_K (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (b : Loc) (D : Data) :
    newPostK (GF := GF) γ P W Pk bFresh b D ⊢ newPost γ P W Pk b D := by
  unfold newPostK newPostKM bFresh
  iintro ⟨Hb, Hs, ⟨Ht, Ho⟩, Hv, Hh, Hr, Hrd, Hdl, Hfk, Hsr, -, -⟩
  unfold newPost
  iframe Hb Hs Ho Hv Hh Ht Hr Hrd Hdl Hfk Hsr

end preds2

end backend
end EtcdGrove
end Perennial
