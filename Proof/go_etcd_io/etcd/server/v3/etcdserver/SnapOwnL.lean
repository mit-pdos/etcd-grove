/- Lean-first (no Rocq counterpart).

**The snapshot path's resources and the stop's slot at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the hSC
lead's P10 plan, #92 7608364206). The start mode `lent : Option (SrvLent GF)` is `none` at a plain start (today's rows,
by `rfl`) and `some L` at a lent (crash-mode) first start, `L` holding what code keeps of a lent start that the plain rows
do not name: the stop image's directory row `L.RD` (`srvStop.keepL`'s) and the snapshot install's ticket `L.Tk`.

**Index by mode, not by inode.** A snapshot install changes the backend's inode (`OpenSnapshotBackend` opens the new
backend at the snapshot file's inode), so the crash arm of `srvSnapResL` takes the inode existentially:
`∃ i, srvSnapResM (some i)` (the stop channels `isStopChansM … (some i)`, code's share `bPathQ … srvRowShare` of the
backend's path), beside the ticket `L.Tk`.

**The ticket `L.Tk γB i J ai`** (the lead's corrections, 2026-12-11): what code holds for the live take (`dataLiveTake`,
`robust/DataLive.lean`), from which the install gets the half-lent snapshot source `snapHeldQ … ½`, at the backend's
inode `i`, the directory `J` of code's share of its path and the applied index `ai`. Generic here; the crash-mode install
(proving-2's M6b-6, `SnapLiveDefs.lean`) instantiates it (`srvLiveTk`); nothing here opens it.

Contents:
* `srvSnapResL`, `srvSnapBootL`, `srvSnapOwnL` with `_mono`, `_of_boot`, `_ro` and the plain bridges (`rfl`);
  `srvSnapBootL_of_M`, the lent start's `srvSnapBootM (some i0)` with the ticket;
* `srvStop.keepML` (`srvStop.keep` at `none`, `srvStop.keepL L.RD` at `some L`), `srvStop.slotL`, `srvStop.slot_introL`;
* `srvStop.restL`, what the stop's cleanup takes of the keep besides the raft part, and `srvStop.keepML_split`;
  `srvStop.dataDirFieldL`;
* `srvStopImgL`, the done-escrow's image at the mode (`srvStopImage` at `none`, the crash stop's `IL L …` at `some L`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachLoan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The snapshot path's read-only bundle at the start mode**: `∃ γm, srvSnapRO … γm` at `none` (`srvSnapROM_none`), the
bundle at the data store's removal fact `L.Rm` at a lent start (P17's `srvSnapROL`: the directory is the store's). -/
def srvSnapROM (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  match lent with
  | none => iprop(∃ γm : GName, srvSnapRO s ci E γr γm)
  | some L => srvSnapROL L.Rm s ci E γr

theorem srvSnapROM_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvSnapROM (GF := GF) none s ci E γr = iprop(∃ γm : GName, srvSnapRO s ci E γr γm) := rfl

instance srvSnapROM_persistent (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvSnapROM (GF := GF) lent s ci E γr) := by
  cases lent <;> unfold srvSnapROM <;> infer_instance

/-- The bundle at some removal fact. -/
theorem srvSnapROM_ex (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvSnapROM (GF := GF) lent s ci E γr ⊢ ∃ Rm : w64 → IProp GF, srvSnapROL Rm s ci E γr := by
  cases lent with
  | none =>
    unfold srvSnapROM
    iintro ⟨%γm, #H⟩
    iexists (snapRmM γm)
    rw [← srvSnapRO_eq_L]
    iexact H
  | some L =>
    unfold srvSnapROM
    iintro #H
    iexists L.Rm
    iexact H

/-- `srvSnapDisk_of_RO` at any removal fact (`srvSnapDisk` reads the storage field only). -/
theorem srvSnapDisk_of_ROL (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Rm : w64 → IProp GF)
    (Er : RNEnv GF) (γn : RNNames GF) :
    srvSnapROL (GF := GF) Rm s ci E γr ∗ isRaftNode Er γn (srvRAddr s) ⊢ srvSnapDisk s γr := by
  iintro ⟨#Hro, #Hrn⟩
  iunfold srvSnapROL at Hro
  icases Hro with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d, %Hp,
    #HL, #Hzl, #HD, #HF, #HFg, #Hvo, #HQ, #HW, #HSs, #HSi, #HH, #HHi, #HSt, -⟩
  iunfold srvSnapDisk
  iexists stp
  iframe HSt

/-- **`srvSnapBoot` at the start mode** (`srvSnapBootL_none`): at a lent start the bundle at `L.Rm` and the ticket at
the applied index `0` (no server removal counter: the store's counts). -/
def srvSnapBootL (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) :
    IProp GF :=
  match lent with
  | none => iprop(∃ γm : GName, srvSnapRO s ci E γr γm ∗ monoNatAuthOwn γm 1 0 ∗
      srvSnapResL none s E γA γr.raft.raft.cl (W64 0))
  | some L => iprop(srvSnapROL L.Rm s ci E γr ∗ ⌜γr.kv.lm = .revocable → L.rowOk E.lpRow γr⌝ ∗
      srvSnapResL (some L) s E γA γr.raft.raft.cl (W64 0))

theorem srvSnapBootL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) :
    srvSnapBootL (GF := GF) none s ci E γr γA = srvSnapBoot s ci E γr γA := rfl

/-- **A lent start's boot rows at the mode**: `NewServer.wp_proofLent`'s `srvSnapBootM (some i0)` (its backend rows;
its bundle at the server's own counter is dropped) with the bundle at the store's removal fact `L.Rm` and the ticket
at the applied index `0`, which the ticket's provider `Htk` gives from code's share of the backend's path (at its
directory `J`, which `srvSnapBootM` keeps existential; the provider reads it off the share, which it gives back). -/
theorem srvSnapBootL_of_M (L : SrvLent GF) (i0 : Fs.Ino) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) (hrow : γr.kv.lm = .revocable → L.rowOk E.lpRow γr)
    (hdf : L.dfSlot = none) :
    srvSnapBootM (GF := GF) (some i0) s ci E γr γA ∗ srvSnapROL L.Rm s ci E γr ∗
        (∀ (γB : backend.BNames) (p : GoString) (J : Fs.Ino), backend.bPathQ γB.db p srvRowShare J -∗
          backend.bPathQ γB.db p srvRowShare J ∗ L.Tk γB i0 J (W64 0)) ⊢
      srvSnapBootL (some L) s ci E γr γA := by
  rw [srvSnapBootL.eq_2, srvSnapResL.eq_2]
  simp only [SrvLent.pathAt, SrvLent.offAt, hdf,
    srvEpochOpen, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  unfold srvSnapBootM srvSnapResM srvBkPathM
  iintro ⟨⟨%γm, -, -, ⟨%d, %al, %dd, %Htie, #Hsc, Hbo, #Hal, #Hdd, ⟨%J, Hp⟩, HdfOff, Hbf⟩⟩, #Hro, Htk⟩
  ihave ⟨Hp, Htk⟩ := Htk $$ %d.γB %(config.backendPathOf dd) %J Hp
  isplitr
  · iexact Hro
  isplitr
  · ipureintro; exact hrow
  iexists i0, J, d, al, dd
  iframe Hsc Hbo Hal Hdd Hp HdfOff Hbf Htk
  ipureintro; exact Htie

/-- The ticket's rows at a larger applied index (`SrvLent.monoOpt`). -/
theorem srvSnapResL_mono (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent) (s : Loc)
    (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (ai ai' : w64) (h : uint.Z ai ≤ uint.Z ai')
    -- (ledger "Amendment D1 run loop") the old generation's batch-lock family, carried
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvSnapResL (GF := GF) lent s E γA cl ai TMs TMh ⊢ srvSnapResL lent s E γA cl ai' TMs TMh := by
  cases lent with
  | none => exact .rfl
  | some L =>
    unfold srvSnapResL
    iintro ⟨%i, %J, %d, %al, %dd, %Htie, Hsc, Hbo, Hal, Hdd, Hp, HdfOff, Hbf, Htk⟩
    iexists i, J, d, al, dd
    iframe Hsc Hbo Hal Hdd Hp HdfOff Hbf
    isplitr
    · ipureintro; exact Htie
    iapply (hmono d.γB i J ai ai' h) $$ Htk

/-- At the plain mode the rows are `srvSnapOwn`'s (`srvSnapOwnL_none`), as entailments for the proof mode. -/
theorem srvSnapOwnL_none_to (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) none s ci E γr γA ai ⊢ srvSnapOwn s ci E γr γA ai := by
  rw [srvSnapOwnL_none]

theorem srvSnapOwnL_none_of (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwn (GF := GF) s ci E γr γA ai ⊢ srvSnapOwnL none s ci E γr γA ai := by
  rw [srvSnapOwnL_none]

/-- `srvSnapOwn_mono` at the mode, the ticket monotone (`SrvLent.monoOpt`). -/
theorem srvSnapOwnL_mono (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent) (s ci : Loc)
    (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai ai' : w64) (h : uint.Z ai ≤ uint.Z ai')
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    srvSnapOwnL (GF := GF) lent s ci E γr γA ai TMs TMh ⊢ srvSnapOwnL lent s ci E γr γA ai' TMs TMh := by
  have hres := srvSnapResL_mono lent hmono s E γA γr.raft.raft.cl ai ai' h TMs TMh
  cases lent with
  | none =>
    unfold srvSnapOwnL
    iintro ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
    ihave Hres := hres $$ Hres
    iexists γm, c
    iframe Hro Ha Hres
    ipureintro
    have : uint.nat ai ≤ uint.nat ai' := by word
    omega
  | some L =>
    rw [srvSnapOwnL.eq_2, srvSnapOwnL.eq_2]
    iintro ⟨#Hro, #Hrow, Hres⟩
    ihave Hres := hres $$ Hres
    isplitr
    · iexact Hro
    iframe Hrow Hres

/-- **The snapshot path's resources past a batch** (`applyAll`'s batch, the applied index `ai'` at most the new ghost
one `g'`): at `none` the server's removal counter raised to `ai'` (`snapRm_raise`, `snapshot`'s `Release`); at a lent
start the store counts, and only the ticket moves. -/
theorem srvSnapOwnL_advance (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent) (s ci : Loc)
    (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (g g' ai' : w64) (h : uint.Z g ≤ uint.Z g')
    (hag : uint.Z ai' ≤ uint.Z g')
    (TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      @metaTMR _ _ _ _ _ γr.raft.raft.cl) :
    srvSnapOwnL (GF := GF) lent s ci E γr γA g TMs ⊢ |==> srvSnapOwnL lent s ci E γr γA g' TMs := by
  iintro H
  ihave H := srvSnapOwnL_mono lent hmono s ci E γr γA g g' h TMs $$ H
  cases lent with
  | none =>
    unfold srvSnapOwnL
    icases H with ⟨%γm, %c, #Hsro, %Hc, Hγm, Hsres⟩
    imod snapRm_raise γm ai' g' c Hc (by word) $$ Hγm with ⟨%c', %Hc', Hγm, -⟩
    imodintro
    iexists γm, c'
    iframe Hsro Hγm Hsres
    ipureintro; exact Hc'
  | some L => imodintro; iexact H

/-- `srvSnapOwn_of_boot` at the mode, at the applied index `0` (the ticket's). -/
theorem srvSnapOwnL_of_boot (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) :
    srvSnapBootL (GF := GF) lent s ci E γr γA ⊢
      srvSnapOwnL lent s ci E γr γA (W64 0) ∗ srvSnapROM lent s ci E γr := by
  cases lent with
  | none =>
    unfold srvSnapBootL srvSnapOwnL srvSnapROM
    iintro ⟨%γm, #Hro, Ha, Hres⟩
    isplitl [Ha Hres]
    · iexists γm, 0
      iframe Hro Ha Hres
      ipureintro; exact Nat.zero_le _
    · iexists γm; iexact Hro
  | some L =>
    rw [srvSnapBootL.eq_2, srvSnapOwnL.eq_2, srvSnapROM.eq_2]
    iintro ⟨#Hro, Hres⟩
    isplitl [Hres]
    · isplitr
      · iexact Hro
      iexact Hres
    iexact Hro

/-- `srvSnapOwn_ro` at the mode (and at any batch-lock family `TMs`: ledger "Amendment D1 start at the families"). -/
theorem srvSnapOwnL_ro (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) (ai : w64)
    {TMs : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF}
    {TMh : ApplyNames → TMFam GF} :
    srvSnapOwnL (GF := GF) lent s ci E γr γA ai TMs TMh ⊢
      srvSnapOwnL lent s ci E γr γA ai TMs TMh ∗ srvSnapROM lent s ci E γr := by
  cases lent with
  | none =>
    unfold srvSnapOwnL srvSnapROM
    iintro ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
    isplitl [Ha Hres]
    · iexists γm, c
      iframe Hro Ha Hres
      ipureintro; exact Hc
    · iexists γm; iexact Hro
  | some L =>
    rw [srvSnapOwnL.eq_2, srvSnapROM.eq_2]
    iintro ⟨#Hro, Hres⟩
    isplitl [Hres]
    · isplitr
      · iexact Hro
      iexact Hres
    iexact Hro

end snap

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's guarantee at the mode** (`SrvLent.Mem`, trivial at `none`): at the server `s`, its read names
`γr`, its member id `nid` and raft's restart commit `c0`. -/
def SrvLent.memAt : Option (SrvLent GF) → Loc → ReadNames → w64 → Nat → Prop
  | none, _, _, _, _ => True
  | some L, s, γr, nid, c0 => L.Mem s γr nid c0

/-- **The stop's keep at the start mode**: `srvStop.keep` at `none` (`srvStop.keepML_none`), `srvStop.keepL` at the
lent start's directory row `L.RD`, with the member's guarantee `L.Mem` at the read names `γr` (what `applyAll`'s
crash-mode snapshot install takes, `applyAll.specSnapM (some L)`; carried by the slot, which `run` keeps). -/
def srvStop.keepML (lent : Option (SrvLent GF)) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (γr : ReadNames) : IProp GF :=
  match lent with
  | none => srvStop.keep s cfg E γrn γk
  | some L => iprop(srvStop.keepL s cfg E γrn γk L.RD ∗ ⌜L.Mem s γr γrn.id γrn.commit0⌝)

theorem srvStop.keepML_none (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF)
    (γrn : RNNames GF) (γk : GName) (γr : ReadNames) :
    srvStop.keepML (GF := GF) none s cfg E γrn γk γr = srvStop.keep s cfg E γrn γk := rfl

theorem srvStop.keepML_some (L : SrvLent GF) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (γr : ReadNames) :
    srvStop.keepML (GF := GF) (some L) s cfg E γrn γk γr =
      iprop(srvStop.keepL s cfg E γrn γk L.RD ∗ ⌜L.Mem s γr γrn.id γrn.commit0⌝) := rfl

/-- **The stop's slot at the start mode** (`srvStop.slot`'s shape over `srvStop.keepML`; `srvStop.slotL_none`).
(#102 item 6, 2026-12-22) With the raft environment's stop mode: raft's records are kept by the crash side
(`RNEnv.keep`) exactly at a lent start. -/
def srvStop.slotL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γk : GName),
    srvStop.keepML lent s cfg E γrn γk Er.γr ∗ ⌜Er.ST = srvTrStopK γk ∧ Er.keep = lent.isSome⌝)

theorem srvStop.slotL_none (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    srvStop.slotL (GF := GF) none s E γrn Er = srvStop.slot s E γrn Er := rfl

/-- **The slot from what a lent start kept** (`srvStop.slot_intro`'s, from `srvStop.keepL` at `L.RD`). -/
theorem srvStop.slot_introL (L : SrvLent GF) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (Er : RNEnv GF) (h : Er.ST = srvTrStopK γk)
    (hk : Er.keep = true)
    (hMem : L.Mem s Er.γr γrn.id γrn.commit0) :
    srvStop.keepL s cfg E γrn γk L.RD ⊢ srvStop.slotL (GF := GF) (some L) s E γrn Er := by
  unfold srvStop.slotL
  iintro H
  iexists cfg, γk
  rw [srvStop.keepML_some]
  iframe H
  ipureintro; exact ⟨hMem, h, hk⟩

/-- **The member's guarantee, read off the slot** (`SrvLent.memAt`; trivial at `none`). -/
theorem srvStop.slotL_mem (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF)
    (Er : RNEnv GF) :
    srvStop.slotL (GF := GF) lent s E γrn Er ⊢
      ⌜SrvLent.memAt lent s Er.γr γrn.id γrn.commit0⌝ ∗ srvStop.slotL lent s E γrn Er := by
  cases lent with
  | none => iintro H; iframe H; ipureintro; trivial
  | some L =>
    unfold srvStop.slotL
    iintro ⟨%cfg, %γk, Hk, %h⟩
    rw [srvStop.keepML_some]
    icases Hk with ⟨Hk, %hm⟩
    isplitr
    · ipureintro; exact hm
    iexists cfg, γk
    rw [srvStop.keepML_some]
    iframe Hk
    ipureintro; exact ⟨hm, h⟩

/-- (#102 item 6, C0, 2026-12-22) **A hash monitor's store reader token** (`monitorKVHash`'s, `monitorCompactHash`'s): the
right to take one reader token for the goroutine's life, lent by `start` out of the stop's slot. Not from the gRPC run
pool (`srvRunPool`, until then): a monitor is in the wait group, so `run` has its token back after `wg.Wait()`,
however the request goroutines' tokens come back. -/
abbrev srvMonTicket (E : apply.AEnv GF) (γg : GoNames) : IProp GF :=
  goLoanTicket γg (mvcc.api.mvccReaders E.γ 1)

/-- **`run`'s right to the two monitors' tokens** once `wg.Wait()` returned (`srvMonOwed_reclaim`). -/
def srvMonOwed (E : apply.AEnv GF) (γg : GoNames) : IProp GF :=
  iprop(goLoanOwed γg (mvcc.api.mvccReaders E.γ 1) ∗ goLoanOwed γg (mvcc.api.mvccReaders E.γ 1))

theorem srvMonTickets_alloc (E : apply.AEnv GF) (γg : GoNames) :
    mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1 ⊢
      |={⊤}=> srvMonTicket (GF := GF) E γg ∗ srvMonTicket E γg ∗ srvMonOwed E γg := by
  iintro ⟨H1, H2⟩
  imod goLoan_alloc γg _ ⊤ $$ H1 with ⟨Ht1, Ho1⟩
  imod goLoan_alloc γg _ ⊤ $$ H2 with ⟨Ht2, Ho2⟩
  imodintro
  iframe Ht1 Ht2
  iunfold srvMonOwed
  iframe Ho1 Ho2

/-- **`run` has the monitors' two tokens back** after `wg.Wait()`. -/
theorem srvMonOwed_reclaim (E : apply.AEnv GF) (γg : GoNames) :
    srvMonOwed (GF := GF) E γg ∗ goNoPending γg ⊢
      |={⊤}=> ▷ (mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1) := by
  iintro ⟨H, #Hn⟩
  iunfold srvMonOwed at H
  icases H with ⟨H1, H2⟩
  imod goLoan_reclaim γg _ $$ [$H1 $Hn] with H1
  imod goLoan_reclaim γg _ $$ [$H2 $Hn] with H2
  imodintro
  inext
  iframe H1 H2

/-- **All `start` lent, back** (`run`, after `s.wg.Wait()`; #102 item 6, 2026-12-27): the requests' readers and the hash
monitors' two tokens. -/
theorem srvLent_collect (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (E : apply.AEnv GF) (γg : GoNames) :
    srvReqRdOwed (GF := GF) γg E.γ E.γlv ∗ srvMonOwed E γg ∗ goNoPending γg ⊢
      |={⊤}=> ▷ (srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1) := by
  iintro ⟨Hr, Hm, #Hn⟩
  imod srvReqRd_collect γg E.γ E.γlv hRdS $$ [Hr] with Hr
  · iframe Hr Hn
  imod srvMonOwed_reclaim E γg $$ [Hm] with Hm
  · iframe Hm Hn
  imodintro
  inext
  iframe Hr Hm

/-- (#102 item 6, C0, 2026-12-22) **The stop's slot less the two store reader tokens lent to the hash monitors**
(`srvStop.slotL_lend`; `srvMonOwed`) **and the requests' readers** (`srvReqRdOwed`, 2026-12-27): the keep
from them, with the member's guarantee apart. `run`'s, which has both back after `wg.Wait()`. -/
def srvStop.slotOwedL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    IProp GF :=
  iprop(⌜SrvLent.memAt lent s Er.γr γrn.id γrn.commit0⌝ ∗
    ∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γk : GName),
      (srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1 -∗ srvStop.keepML lent s cfg E γrn γk Er.γr) ∗
      ⌜Er.ST = srvTrStopK γk ∧ Er.keep = lent.isSome⌝)

/-- The keep's store reader tokens, two of them apart, and the requests' readers. -/
theorem srvStop.keepML_lend (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (lent : Option (SrvLent GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName)
    (γr : ReadNames) :
    srvStop.keepML (GF := GF) lent s cfg E γrn γk γr ⊢
      srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1 ∗
      (srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1 -∗ srvStop.keepML lent s cfg E γrn γk γr) := by
  obtain ⟨m, hm⟩ := srvKeepRdN_two
  cases lent with
  | none =>
    rw [srvStop.keepML_none]
    iintro H
    icases srvStop.keep_lend s cfg E γrn γk $$ H with ⟨Hh, H, Hk⟩
    rw [hm]
    icases (hRdS E.γ (m + 1) 1).1 $$ H with ⟨H, H1⟩
    icases (hRdS E.γ m 1).1 $$ H with ⟨H, H2⟩
    iframe Hh H1 H2
    iintro ⟨Hh, H1, H2⟩
    iapply Hk
    iframe Hh
    iapply (hRdS E.γ (m + 1) 1).2
    iframe H1
    iapply (hRdS E.γ m 1).2
    iframe H H2
  | some L =>
    rw [srvStop.keepML_some]
    unfold srvStop.keepL
    iintro ⟨⟨Hc, Hk, Hg, Hl, Ha, H, Hrest⟩, %hmem⟩
    rw [hm]
    icases (hRdS E.γ (m + 1) 1).1 $$ H with ⟨H, H1⟩
    icases (hRdS E.γ m 1).1 $$ H with ⟨H, H2⟩
    iframe Hg H1 H2
    iintro ⟨Hg, H1, H2⟩
    isplitl
    · iframe Hc Hk Hg Hl Ha
      isplitl [H H1 H2]
      · iapply (hRdS E.γ (m + 1) 1).2
        iframe H1
        iapply (hRdS E.γ m 1).2
        iframe H H2
      iexact Hrest
    ipureintro; exact hmem

/-- **`start` lends the hash monitors two store reader tokens of the stop's slot, and the requests their readers.** -/
theorem srvStop.slotL_lend (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (lent : Option (SrvLent GF)) (s : Loc)
    (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    srvStop.slotL (GF := GF) lent s E γrn Er ⊢
      srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvStop.slotOwedL lent s E γrn Er := by
  iintro H
  icases srvStop.slotL_mem lent s E γrn Er $$ H with ⟨%hm, H⟩
  iunfold srvStop.slotL at H
  icases H with ⟨%cfg, %γk, Hk, %h⟩
  icases srvStop.keepML_lend hRdS lent s cfg E γrn γk Er.γr $$ Hk with ⟨Hh, H1, H2, Hk⟩
  iframe Hh H1 H2
  iunfold srvStop.slotOwedL
  isplitr
  · ipureintro; exact hm
  iexists cfg, γk
  iframe Hk
  ipureintro; exact h

/-- **What the stop's cleanup takes of the keep, at the start mode**: at `none` the three sealed consumers' parts
(`srvStop.keep_split`'s, what `stopCleanupImage.spec` takes); at a lent start `srvStop.keepL`'s rows but the raft part's
(`rnStopClaim`, `srvTrKeyOf`), the image's directory row `L.RD` in place of `srvRestartDirs`. -/
def srvStop.restL (lent : Option (SrvLent GF)) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) : IProp GF :=
  match lent with
  | none => iprop(srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗ srvStop.imagePart s cfg γrn)
  | some L => iprop(
      srvReqRdStock E.γ E.γlv ∗
      (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E ∗
      mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
      (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp) ∗
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
      srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = cfg.DedicatedWALDir'⌝) ∗
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
      L.RD)

theorem srvStop.restL_none (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF)
    (γrn : RNNames GF) :
    srvStop.restL (GF := GF) none s cfg E γrn =
      iprop(srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗ srvStop.imagePart s cfg γrn) := rfl

/-- **The keep, split for `run`'s shutdown, at the start mode**: `raftNode.stop`'s pieces from the live transport
(`srvStop.raft_stop` at `none`; `srvTrStopK_of` at a lent start), and the cleanup's rows (`srvStop.restL`). -/
theorem srvStop.keepML_split (lent : Option (SrvLent GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName)
    (γr : ReadNames) :
    srvStop.keepML (GF := GF) lent s cfg E γrn γk γr ⊢
      (srvMemberIDAddr s ↦□ γrn.id -∗ srvTrStop γrn.node s -∗ rnStopClaim γrn ∗ srvTrStopK γk) ∗ srvStop.restL lent s cfg E γrn := by
  cases lent with
  | none =>
    rw [srvStop.keepML_none, srvStop.restL_none]
    iintro H
    icases (srvStop.keep_split s cfg E γrn γk) $$ H with ⟨Hrp, Hclp, Hcsp, Himp⟩
    isplitl [Hrp]
    · iintro #Hm Ht
      iapply srvStop.raft_stop s γrn γk
      iframe Hrp Hm Ht
    iframe Hclp Hcsp Himp
  | some L =>
    rw [srvStop.keepML_some]
    unfold srvStop.keepL srvStop.restL
    iintro ⟨H, -⟩
    icases H with ⟨Hc, #Hk, Hrest⟩
    isplitl [Hc]
    · iintro #Hm Ht
      iframe Hc
      iapply srvTrStopK_of γrn.node γrn.id s γk
      iframe Hk Hm Ht
    iexact Hrest

/-- **The configuration's data directory field** (persistent; `srvStop.dataDirField` at the mode). -/
theorem srvStop.dataDirFieldL (lent : Option (SrvLent GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName)
    (γr : ReadNames) :
    srvStop.keepML (GF := GF) lent s cfg E γrn γk γr ⊢
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗ srvStop.keepML lent s cfg E γrn γk γr := by
  cases lent with
  | none => exact srvStop.dataDirField s cfg E γrn γk
  | some L =>
    rw [srvStop.keepML_some]
    unfold srvStop.keepL
    iintro ⟨⟨Hc, #Hk, Hg, Hl, #Ha, Hr, #Hret, Hcp, Hreg, #Hdd, Hrest⟩, %hm⟩
    iframe Hdd
    isplitl
    · iframe Hc Hk Hg Hl Ha Hr Hret Hcp Hreg Hrest
    ipureintro; exact hm

/-- **The done-escrow's image at the start mode**: the stopped member's image, at auth off, at `none` (`srvStopImage`, `srvDoneInv`'s,
`srvStopImgL_none`); at a lent start the crash stop's `IL L ρ.rd γrn dd` (what the stop leaves at the crash mode,
option (b) of the P10 plan: piece 3 fixes `IL`; the threading here is generic in it). -/
def srvStopImgL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF) (lent : Option (SrvLent GF))
    (ρ : ReqNames) (γrn : RNNames GF) (dd : GoString) : IProp GF :=
  match lent with
  | none => srvStopImage ρ.rd.raft.raft ρ γrn.id dd
  | some L => IL L ρ.rd γrn dd

theorem srvStopImgL_none (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF) (ρ : ReqNames)
    (γrn : RNNames GF) (dd : GoString) :
    srvStopImgL (GF := GF) IL none ρ γrn dd = srvStopImage ρ.rd.raft.raft ρ γrn.id dd := rfl

/-- The image reads no wait registry (`srvDoneInv_wait`'s: `start` hands `run` the request names with a fresh one). -/
theorem srvStopImgL_wait (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF) (lent : Option (SrvLent GF))
    (ρ : ReqNames) (w : GName) (γrn : RNNames GF) (dd : GoString) :
    srvStopImgL (GF := GF) IL lent { ρ with wait := w } γrn dd = srvStopImgL IL lent ρ γrn dd := by
  cases lent <;> rfl

/-- The crash image's placeholder at the plain mode, where the specs read none (`srvStopImgL`'s `none` arm): the
default of the specs' `IL` binder. -/
def srvImgNone : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF := fun _ _ _ _ => iprop(True)

end stop

end EtcdGrove
end Perennial
