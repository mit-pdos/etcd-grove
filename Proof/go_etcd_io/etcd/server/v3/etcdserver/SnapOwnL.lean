/- Lean-first (no Rocq counterpart).

**The snapshot path's resources and the stop's slot at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the hSC
lead's P10 plan, #92 7608364206). The start mode `lent : Option (SrvLent GF)` is `none` at a plain start (today's rows,
by `rfl`) and `some L` at a lent (crash-mode) first start, `L` holding what code keeps of a lent start that the plain rows
do not name: the stop image's directory row `L.RD` (`srvStop.keepL`'s) and the snapshot install's ticket `L.Tk`.

**Index by mode, not by inode.** A snapshot install changes the backend's inode (`OpenSnapshotBackend` opens the new
backend at the snapshot file's inode), so the crash arm of `srvSnapResL` takes the inode existentially:
`∃ i, srvSnapResM (some i)` (the stop channels `isStopChansM … (some i)`, code's share `bPathQ … srvRowShare` of the
backend's path), beside the ticket `L.Tk`.

**The ticket `L.Tk i J ai`** (the lead's corrections, 2026-12-11): what code holds for the live take (`dataLiveTake`,
`robust/DataLive.lean`), from which the install gets the half-lent snapshot source `snapHeldQ … ½`, at the backend's
inode `i`, the directory `J` of code's share of its path and the applied index `ai`. Generic here; the crash-mode install
(proving-2's M6b-6, `SnapLiveDefs.lean`) instantiates it (`srvLiveTk`); nothing here opens it.

Contents:
* `srvSnapROLent` (the bundle at the mode: `srvSnapROL L.Rm` at a lent start, P17), `srvSnapResL`, `srvSnapBootL`, `srvSnapOwnL` with `_mono`, `_of_boot`, `_ro` and the plain bridges (`rfl`);
  `srvSnapBootL_of_M`, the lent start's `srvSnapBootM (some i0)` with the ticket;
* `srvStop.keepML` (`srvStop.keep` at `none`, `srvStop.keepL L.RD` at `some L`), `srvStop.slotL`, `srvStop.slot_introL`;
* `srvStop.restL`, what the stop's cleanup takes of the keep besides the raft part, and `srvStop.keepML_split`;
  `srvStop.dataDirFieldL`;
* `srvStopImgL`, the done-escrow's image at the mode (`srvDiskImage` at `none`, the crash stop's `IL L …` at `some L`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **What code keeps at a lent first start beyond the plain rows** (see the file header): the stop image's directory
row `RD` (`srvStop.keepL`'s, the plain start's `srvRestartDirs`) and the snapshot install's ticket `Tk i J ai`, at the
current backend's inode `i`, the directory `J` of code's share of its path, and the applied index `ai` (piece 2's
`srvLiveTk` is the member instance, `SnapLiveDefs.lean`). (P17 merge, 2026-12-11) And the snapshot directory's removal
facts `Rm` (`srvSnapBootM`'s at the crash tag: the data store's, `dataRmG`), at which the lent start's snapshot bundle is
`srvSnapROL Rm` (`srvSnapROLent`). -/
structure SrvLent (GF : BundledGFunctors) where
  RD : IProp GF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp GF
  Rm : w64 → IProp GF

/-- The ticket is monotone in the applied index (what `srvSnapOwnL_mono` needs at a lent start). -/
def SrvLent.TkMono {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] (L : SrvLent GF) : Prop :=
  ∀ (i J : Fs.Ino) (a a' : w64), uint.Z a ≤ uint.Z a' → L.Tk i J a ⊢ L.Tk i J a'

/-- `SrvLent.TkMono` at the mode (trivial at `none`). -/
def SrvLent.monoOpt {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] :
    Option (SrvLent GF) → Prop
  | none => True
  | some L => L.TkMono

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvSnapRes` at the start mode and the applied index `ai`**: today's at `none` (`srvSnapResL_none`, `ai` unused);
at a lent start `srvSnapResM (some i)`'s rows at the current backend's inode `i`, the directory `J` of code's share of
the path exposed, and the ticket `L.Tk i J ai`. -/
def srvSnapResL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    (ai : w64) : IProp GF :=
  match lent with
  | none => srvSnapRes s E γA cl
  | some L => iprop(∃ (i J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some i) cl γA d ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ backend.bPathQ d.γB.db (config.backendPathOf dd) srvRowShare J ∗
      backend.bFile d.γB (config.backendPathOf dd) ∗ L.Tk i J ai)

theorem srvSnapResL_none (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (ai : w64) :
    srvSnapResL (GF := GF) none s E γA cl ai = srvSnapRes s E γA cl := rfl

/-- (P17 merge) **The snapshot path's persistent bundle at the start mode**: `srvSnapRO … γm` at `none` (today's,
`srvSnapROLent_none`); at a lent start `srvSnapROL L.Rm`, the directory at the data store's removal facts (`γm` unused). -/
def srvSnapROLent (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) :
    IProp GF :=
  match lent with
  | none => srvSnapRO s ci E γr γm
  | some L => srvSnapROL L.Rm s ci E γr

instance srvSnapROLent_persistent (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γm : GName) : Persistent (srvSnapROLent (GF := GF) lent s ci E γr γm) := by
  cases lent <;> unfold srvSnapROLent <;> infer_instance

theorem srvSnapROLent_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) :
    srvSnapROLent (GF := GF) none s ci E γr γm = srvSnapRO s ci E γr γm := rfl

/-- **`srvSnapBoot` at the start mode** (`srvSnapBootL_none`), the ticket at the applied index `0`. -/
def srvSnapBootL (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) :
    IProp GF :=
  iprop(∃ γm : GName, srvSnapROLent lent s ci E γr γm ∗ monoNatAuthOwn γm 1 0 ∗
    srvSnapResL lent s E γA γr.raft.raft.cl (W64 0))

theorem srvSnapBootL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) :
    srvSnapBootL (GF := GF) none s ci E γr γA = srvSnapBoot s ci E γr γA := rfl

/-- **A lent start's boot rows at the mode**: `NewServer.wp_proofLent`'s `srvSnapBootM (some i0)` with the ticket at
the applied index `0`, which the ticket's provider `Htk` gives from code's share of the backend's path (at its
directory `J`, which `srvSnapBootM` keeps existential; the provider reads it off the share, which it gives back). -/
theorem srvSnapBootL_of_M (L : SrvLent GF) (i0 : Fs.Ino) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) :
    srvSnapBootM (GF := GF) (some i0) L.Rm s ci E γr γA ∗
        (∀ (db : backend.DBNames) (p : GoString) (J : Fs.Ino), backend.bPathQ db p srvRowShare J -∗
          backend.bPathQ db p srvRowShare J ∗ L.Tk i0 J (W64 0)) ⊢
      srvSnapBootL (some L) s ci E γr γA := by
  unfold srvSnapBootM srvSnapBootL srvSnapResL srvSnapResM srvBkPathM srvSnapROT srvSnapROLent
  iintro ⟨⟨%γm, #Hro, Ha, ⟨%d, %al, %dd, %Htie, #Hsc, Hbo, #Hal, #Hdd, ⟨%J, Hp⟩, Hbf⟩⟩, Htk⟩
  ihave ⟨Hp, Htk⟩ := Htk $$ %d.γB.db %(config.backendPathOf dd) %J Hp
  iexists γm
  iframe Hro Ha
  iexists i0, J, d, al, dd
  iframe Hsc Hbo Hal Hdd Hp Hbf Htk
  ipureintro; exact Htie

/-- **`srvSnapOwn` at the start mode** (`srvSnapOwnL_none`): the same rows, the backend's own resources at the mode. -/
def srvSnapOwnL (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64) : IProp GF :=
  iprop(∃ (γm : GName) (c : Nat), srvSnapROLent lent s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
    monoNatAuthOwn γm 1 c ∗ srvSnapResL lent s E γA γr.raft.raft.cl ai)

theorem srvSnapOwnL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) none s ci E γr γA ai = srvSnapOwn s ci E γr γA ai := rfl

/-- `srvSnapOwn_mono` at the mode, the ticket monotone (`SrvLent.monoOpt`). -/
theorem srvSnapOwnL_mono (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent) (s ci : Loc)
    (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai ai' : w64) (h : uint.Z ai ≤ uint.Z ai') :
    srvSnapOwnL (GF := GF) lent s ci E γr γA ai ⊢ srvSnapOwnL lent s ci E γr γA ai' := by
  have hres : srvSnapResL (GF := GF) lent s E γA γr.raft.raft.cl ai ⊢
      srvSnapResL lent s E γA γr.raft.raft.cl ai' := by
    cases lent with
    | none => exact .rfl
    | some L =>
      unfold srvSnapResL
      iintro ⟨%i, %J, %d, %al, %dd, %Htie, Hsc, Hbo, Hal, Hdd, Hp, Hbf, Htk⟩
      iexists i, J, d, al, dd
      iframe Hsc Hbo Hal Hdd Hp Hbf
      isplitr
      · ipureintro; exact Htie
      iapply (hmono i J ai ai' h) $$ Htk
  iintro H
  iunfold srvSnapOwnL at H
  icases H with ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
  ihave Hres := hres $$ Hres
  iunfold srvSnapOwnL
  iexists γm, c
  iframe Hro Ha Hres
  ipureintro
  have : uint.nat ai ≤ uint.nat ai' := by word
  omega

/-- `srvSnapOwn_of_boot` at the mode, at the applied index `0` (the ticket's). -/
theorem srvSnapOwnL_of_boot (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) :
    srvSnapBootL (GF := GF) lent s ci E γr γA ⊢
      srvSnapOwnL lent s ci E γr γA (W64 0) ∗ ∃ γm : GName, srvSnapROLent lent s ci E γr γm := by
  iintro H
  iunfold srvSnapBootL at H
  icases H with ⟨%γm, #Hro, Ha, Hres⟩
  isplitl [Ha Hres]
  · iunfold srvSnapOwnL
    iexists γm, 0
    iframe Hro Ha Hres
    ipureintro; exact Nat.zero_le _
  · iexists γm; iexact Hro

/-- `srvSnapOwn_ro` at the mode. -/
theorem srvSnapOwnL_ro (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) lent s ci E γr γA ai ⊢
      srvSnapOwnL lent s ci E γr γA ai ∗ ∃ γm : GName, srvSnapROLent lent s ci E γr γm := by
  iintro H
  iunfold srvSnapOwnL at H
  icases H with ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
  isplitl [Ha Hres]
  · iunfold srvSnapOwnL
    iexists γm, c
    iframe Hro Ha Hres
    ipureintro; exact Hc
  · iexists γm; iexact Hro

end snap

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The stop's keep at the start mode**: `srvStop.keep` at `none` (`srvStop.keepML_none`), `srvStop.keepL` at the
lent start's directory row `L.RD`. -/
def srvStop.keepML (lent : Option (SrvLent GF)) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) : IProp GF :=
  match lent with
  | none => srvStop.keep s cfg E γrn γk
  | some L => srvStop.keepL s cfg E γrn γk L.RD

theorem srvStop.keepML_none (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF)
    (γrn : RNNames GF) (γk : GName) :
    srvStop.keepML (GF := GF) none s cfg E γrn γk = srvStop.keep s cfg E γrn γk := rfl

theorem srvStop.keepML_some (L : SrvLent GF) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keepML (GF := GF) (some L) s cfg E γrn γk = srvStop.keepL s cfg E γrn γk L.RD := rfl

/-- **The stop's slot at the start mode** (`srvStop.slot`'s shape over `srvStop.keepML`; `srvStop.slotL_none`). -/
def srvStop.slotL (lent : Option (SrvLent GF)) (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γk : GName),
    srvStop.keepML lent s cfg E γrn γk ∗ ⌜Er.ST = srvTrStopK γk⌝)

theorem srvStop.slotL_none (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) :
    srvStop.slotL (GF := GF) none s E γrn Er = srvStop.slot s E γrn Er := rfl

/-- **The slot from what a lent start kept** (`srvStop.slot_intro`'s, from `srvStop.keepL` at `L.RD`). -/
theorem srvStop.slot_introL (L : SrvLent GF) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (Er : RNEnv GF) (h : Er.ST = srvTrStopK γk) :
    srvStop.keepL s cfg E γrn γk L.RD ⊢ srvStop.slotL (GF := GF) (some L) s E γrn Er := by
  unfold srvStop.slotL
  iintro H
  iexists cfg, γk
  rw [srvStop.keepML_some]
  iframe H
  ipureintro; exact h

/-- **What the stop's cleanup takes of the keep, at the start mode**: at `none` the three sealed consumers' parts
(`srvStop.keep_split`'s, what `stopCleanupImage.spec` takes); at a lent start `srvStop.keepL`'s rows but the raft part's
(`rnStopClaim`, `srvTrKeyOf`), the image's directory row `L.RD` in place of `srvRestartDirs`. -/
def srvStop.restL (lent : Option (SrvLent GF)) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) : IProp GF :=
  match lent with
  | none => iprop(srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗ srvStop.imagePart s cfg γrn)
  | some L => iprop(
      (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E ∗
      mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
      (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp ∗
        ((⌜cp = GoInterface.nil⌝ ∗ mvcc.api.mvccReaders E.γ 1) ∨
          ⌜cp ≠ GoInterface.nil ∧ cfg.AutoCompactionRetention' ≠ W64 0⌝)) ∗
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
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keepML (GF := GF) lent s cfg E γrn γk ⊢
      (srvTrStop s -∗ rnStopClaim γrn ∗ srvTrStopK γk) ∗ srvStop.restL lent s cfg E γrn := by
  cases lent with
  | none =>
    rw [srvStop.keepML_none, srvStop.restL_none]
    iintro H
    icases (srvStop.keep_split s cfg E γrn γk) $$ H with ⟨Hrp, Hclp, Hcsp, Himp⟩
    isplitl [Hrp]
    · iintro Ht
      iapply srvStop.raft_stop s γrn γk
      iframe Hrp Ht
    iframe Hclp Hcsp Himp
  | some L =>
    rw [srvStop.keepML_some]
    unfold srvStop.keepL srvStop.restL
    iintro H
    icases H with ⟨Hc, #Hk, Hrest⟩
    isplitl [Hc]
    · iintro Ht
      iframe Hc
      iapply srvTrStopK_of s γk
      iframe Hk Ht
    iexact Hrest

/-- **The configuration's data directory field** (persistent; `srvStop.dataDirField` at the mode). -/
theorem srvStop.dataDirFieldL (lent : Option (SrvLent GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keepML (GF := GF) lent s cfg E γrn γk ⊢
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗ srvStop.keepML lent s cfg E γrn γk := by
  cases lent with
  | none => exact srvStop.dataDirField s cfg E γrn γk
  | some L =>
    rw [srvStop.keepML_some]
    unfold srvStop.keepL
    iintro ⟨Hc, #Hk, Hl, #Ha, Hr, #Hret, Hcp, Hreg, #Hdd, Hrest⟩
    iframe Hdd
    iframe Hc Hk Hl Ha Hr Hret Hcp Hreg Hrest

/-- **The done-escrow's image at the start mode**: the stopped member's image at `none` (`srvDoneInv`'s,
`srvStopImgL_none`); at a lent start the crash stop's `IL L ρ.rd γrn dd` (what the stop leaves at the crash mode,
option (b) of the P10 plan: piece 3 fixes `IL`; the threading here is generic in it). -/
def srvStopImgL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF) (lent : Option (SrvLent GF))
    (ρ : ReqNames) (γrn : RNNames GF) (dd : GoString) : IProp GF :=
  match lent with
  | none => srvDiskImage ρ.rd.raft.raft ρ γrn.id dd
  | some L => IL L ρ.rd γrn dd

theorem srvStopImgL_none (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF) (ρ : ReqNames)
    (γrn : RNNames GF) (dd : GoString) :
    srvStopImgL (GF := GF) IL none ρ γrn dd = srvDiskImage ρ.rd.raft.raft ρ γrn.id dd := rfl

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
