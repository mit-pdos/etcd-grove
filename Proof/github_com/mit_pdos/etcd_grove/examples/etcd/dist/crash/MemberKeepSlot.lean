/- Lean-first (no Rocq counterpart).

# A member's keep pieces fixed to the server's keep slot (P4-2, `notes/etcd-crash-t7.md` § "P4-2")

P4's gap 2 (§ "P4-1"): `member_crash_boot` quantified the keep pieces `KeepF KeepB KeepBc` with nothing tying them
to what `NewServer` builds. Here they are tied to the etcdserver-level slot `srvKeepAt` (`SrvKeep.lean`):

* `memberKbOf`/`memberKbcOf`: the slot's open/closed backend keeps at a member: the restart's facts at the run's
  names and T10's piece (`KeepB`/`KeepBc`, still abstract: T10's concrete keeps; K-2, 2026-12-03: the backend's
  open record `dbCrashKeep` is no longer a row of the open keep, it is the running backend's commit invariant's).
  So `srvKeepAt`'s `.restart true true` phase is `memberKeepR` at `KeepB`, `.restart true false`/`.stopped`
  `memberKeepR` at `KeepBc`.
* `memberKeepFOf`: the keep before raft's durability is the slot's `.first` and `.restart false _` phases (B4 §6.2: `KeepF` stops being
  abstract).
* `memberKeepS_of_srvKeepAt`: the slot's content at any phase, with the cluster's facts and a later credit, is
  `memberKeepS` at these pieces: what the crash obligation of P4 passes to the crash law (`hcrash`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The slot's open backend keep at member `id` (`srvKeepAt`'s `Kb`), at generation `L`: the restart's facts at the
run's names and T10's open piece `KeepB L k` (which holds the backend's open record through the backend's
invariant). -/
def memberKbOf (id : w64) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) (k : SrvKN GF) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(etcdstart.memberRestartFacts k.γ k.ρo id ∗ KeepB L k)

/-- The slot's closed backend keep at member `id` (`srvKeepAt`'s `Kbc`): the restart's facts and T10's closed
piece `KeepBc L k`. -/
def memberKbcOf (id : w64) (KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF)
    (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(etcdstart.memberRestartFacts k.γ k.ρo id ∗ KeepBc L k)

/-- **The keep slot's key names KV names `kvCongr` to the cluster's `γk`** (P3-2): every witness the key holds of
was written by names `kvCongr` to `γk`. The boot records it in the generation slot (a first start's key `srvKeyF ρ`
and a restart's `srvKeyR ρo γm D`, at `memberGen_boot.law`'s `kvCongr`), and the keep passes it to `memberRestart`.
(B4 S8, 2026-12-04) With the prefixes' map (`memberNmOk`). -/
def memberKrOk (γk : KVNames) (kr : SrvKeepKey GF) : Prop :=
  ∀ ph (k : SrvKN GF), kr ph k → etcd_dist.memberNmOk γk k.ρo

/-- **The member's facts the generation slot records at its booted arm** (B4 S8, 2026-12-04; `notes/etcd-crash-b4.md`
§8, §9): the snapshot map `γd` of the keep slot is the member's (`C.γ.snapLoc`), the member's prefix good
(`idPfxOk`) with its facts' invariant at the cluster's prefixes' map `C.gen` (`idPfxInv`), and its node's boot token
(`nodeBootG`, from the start's slice: `memberDistFacts`): what a first start's leftovers (`memberFirstL`) need again
after a crash before raft's durability moved (B4-F0). Persistent. -/
def memberSlotIds (C : etcd_dist.MemberCl) (id : w64) (γd : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(⌜C.γ.snapLoc id = some γd ∧ idPfxOk (idPfxOf (W16 (uint.Z id)))⌝ ∗
    idPfxInv C.gen (idPfxOf (W16 (uint.Z id))) ∗ nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl)

instance memberSlotIds_persistent (C : etcd_dist.MemberCl) (id : w64) (γd : GName) (L : GooseLocalGS GF) :
    Persistent (memberSlotIds (G := G) C id γd L) := by
  unfold memberSlotIds; infer_instance

/-- **The keep before raft's durability, fixed** (B4 §6.2; P4-5: a restart's before `newRaftNode` too): the slot's
content at one of its phases before raft's state moved (`SrvKeepPh.preRaft`: the `.first` phases and
`.restart false _`), at the member's raft names `C.γ` with the generation's fresh registry `r` (P4-23: every
generation boots with a fresh registry, decided by etcd-grove-03), data directory `cfg.DataDir'` and the backend keeps above,
at some snapshot map `γd`, restart raft state `Sr` and key `kr` (the generation's: fixed per run, so not
parameters of a keep shared by every generation). (B4 S6, 2026-12-04) The pre-boot case (P4-15: the generation's
untouched `memberGen`) is no longer a disjunct here: it is `memberKeepS`'s third case (`memberKeepP`'s crash law). (B4 S5,
2026-12-04) The slot's key names KV names `kvCongr` to the cluster's (`memberKrOk`, which `memberGenSlot` records):
the `.first true true true` case's restart keep `memberKeepR` needs it. (B4 S8) With the member's facts the
generation slot records (`memberSlotIds`). -/
def memberKeepFOf (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (ph : SrvKeepPh), ⌜ph.preRaft⌝ ∗
    ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗ srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr ph)

theorem memberKrOk_keyF {γk : KVNames} {ρ : ReqNames} (γ : SrvRaft) (γc γi γo γoq : GName) (a : WalA GF)
    (sd : w64 → IProp GF) (x : CrashNames) (γw γbk γd γdr : GName) (h : etcd_dist.memberNmOk γk ρ) :
    memberKrOk (GF := GF) γk (srvKeyF ρ γ γc γi γo γoq a sd x γw γbk γd γdr) := by
  intro _ k hk; unfold srvKeyF at hk; rw [hk.1]; exact h

theorem memberKrOk_keyR {γk : KVNames} {ρo : ReqNames} (γm : GName) (D : backend.Data)
    (h : etcd_dist.memberNmOk γk ρo) : memberKrOk (GF := GF) γk (srvKeyR ρo γm D) := by
  intro _ k hk; unfold srvKeyR at hk; rw [hk.1]; exact h

/-- `srvKNOk` reads the registry name only through its own `∃ r`: a witness of the names with any registry is
one of the names (P4-23). -/
theorem srvKNOk_reg {γ : SrvRaft} {r : GName} {id : w64} {dd : GoString} {k : SrvKN GF}
    (h : srvKNOk { γ with reg := r } id dd k) : srvKNOk γ id dd k := by
  obtain ⟨⟨r', hr⟩, rest⟩ := h
  exact ⟨⟨r', hr⟩, rest⟩

/-- **The slot's content is `memberKeepS`** at the fixed pieces: `.first` phases and `.restart false _` are
`KeepF`, `.restart true true` is `memberKeepR` at the open backend keep, `.restart true false` and `.stopped`
`memberKeepRK` at the closed one. -/
theorem memberKeepS_of_srvKeepAt (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (r γd : GName) (Sr : RaftState) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (L : GooseLocalGS GF) (ph : SrvKeepPh) (hkr : memberKrOk C.γk kr) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗ memberSlotIds C id γd L ∗
      srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr ph ⊢
    memberKeepS C cfg id (memberKeepFOf C cfg id KeepB KeepBc) KeepB KeepBc L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro ⟨Hcf, Hlc, #Hids, Hk⟩
  iunfold memberKeepS
  cases ph with
  | first n s e =>
    ileft
    iunfold memberKeep
    iframe Hcf Hlc
    ileft
    iunfold memberKeepFOf
    iexists r, γd, Sr, kr, .first n s e
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; exact hkr
    iframe Hids
    iexact Hk
  | restart n o =>
    cases n with
    | false =>
      ileft
      iunfold memberKeep
      iframe Hcf Hlc
      ileft
      iunfold memberKeepFOf
      iexists r, γd, Sr, kr, .restart false o
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact hkr
      iframe Hids
      iexact Hk
    | true =>
    cases o with
    | true =>
      ileft
      iunfold memberKeep
      iframe Hcf Hlc
      iright
      simp only [srvKeepAt, ite_true]
      icases Hk with ⟨%k, ⟨%hk, %hkk⟩, ⟨Hdur, Hwal⟩, Hsnap, Hsp, Hkb, Hγi, -⟩
      iunfold memberKbOf at Hkb
      icases Hkb with ⟨Hrf, Hb⟩
      iunfold memberKeepR
      iexists k
      iframe Hrf Hdur Hwal Hsnap Hsp Hb Hγi
      ipureintro; exact ⟨srvKNOk_reg hk, hkr _ _ hkk⟩
    | false =>
      iright
      ileft
      iunfold memberKeepRK
      iframe Hcf Hlc
      simp only [srvKeepAt, Bool.false_eq_true, ite_false, ite_true]
      icases Hk with ⟨%k, ⟨%hk, %hkk⟩, ⟨Hdur, Hwal⟩, Hsnap, Hsp, Hkb, Hγi, -⟩
      iunfold memberKbcOf at Hkb
      icases Hkb with ⟨Hrf, Hb⟩
      iunfold memberKeepR
      iexists k
      iframe Hrf Hdur Hwal Hsnap Hsp Hb Hγi
      ipureintro; exact ⟨srvKNOk_reg hk, hkr _ _ hkk⟩
  | stopped =>
    iright
    ileft
    iunfold memberKeepRK
    iframe Hcf Hlc
    simp only [srvKeepAt]
    icases Hk with ⟨%k, ⟨%hk, %hkk⟩, Hdur, Hwal, Hsnap, Hsp, Hkb, Hγi, -⟩
    iunfold memberKbcOf at Hkb
    icases Hkb with ⟨Hrf, Hb⟩
    iunfold memberKeepR
    iexists k
    iframe Hrf Hdur Hwal Hsnap Hsp Hb Hγi
    ipureintro; exact ⟨srvKNOk_reg hk, hkr _ _ hkk⟩

/-- (hF0e D1, 2026-12-07) **The slot after raft's durability moved, in a first start, with the first image not yet
committed**: `.first true true true`'s content at a witness `k` with `γi` pending (`srvFirstPend`: its half,
`false`, the loop's half of the WAL view at `rnViewK0` with the fresh flag, the empty snapshot map at `γd`, the data
row and the WAL area's persistent pieces; etcd-grove-03's fragment, #84 7468444054, and ruling 7471648132), with the
cluster's facts, a later credit and the member's facts (`memberSlotIds` at `γd`). A crash here goes to the first
start's leftovers (`memberFirstL`, route 2: the hF0e plan's S3b), not to a restart: the backend has no image. -/
def memberKeepFTP (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (r γd : GName) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (L : GooseLocalGS GF) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ memberSlotIds C id γd L ∗ ∃ k : SrvKN GF,
    ⌜srvKNOk { C.γ with reg := r } id cfg.DataDir' k ∧ kr (.first true true true) k⌝ ∗
    (srvDurKeep k.γ id k.νk k.h ∗ srvWalKeep k.h) ∗
    osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ memberKbOf id KeepB L k ∗
    srvFirstPend k γd cfg.DataDir')

/-- **The slot after raft's durability moved, in a first start, is a restart keep** (B4 S5): at `.first true true
true` the slot holds `.restart true true`'s content at a witness `k` (`srvKeepAt`, route 1), so with the cluster's facts
and a later credit it is `memberKeepRK` at the open backend keep, as `memberKeepS_of_srvKeepAt`'s `.restart true true`
case. (hF0e D1, 2026-12-07) Once the first image is committed (`γi` shot, which `memberKeepR` now holds); before,
`memberKeepFTP` (route 2). -/
theorem memberKeepRK_of_firstT (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (r γd : GName) (Sr : RaftState) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (L : GooseLocalGS GF) (hkr : memberKrOk C.γk kr) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗ memberSlotIds C id γd L ∗
      srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
        (.first true true true) ⊢
    memberKeepRK C cfg id KeepB L ∨ memberKeepFTP C cfg id r γd KeepB kr L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro ⟨Hcf, Hlc, #Hids, Hk⟩
  simp only [srvKeepAt, ite_true]
  icases Hk with ⟨-, %k, ⟨%hk, %hkk⟩, ⟨Hdur, Hwal⟩, Hsp, Hkb, (⟨#Hγi, Hsnap⟩ | Hpend)⟩
  · ileft
    iunfold memberKeepRK
    iframe Hcf Hlc
    iunfold memberKbOf at Hkb
    icases Hkb with ⟨Hrf, Hb⟩
    iunfold memberKeepR
    iexists k
    iframe Hrf Hdur Hwal Hsnap Hsp Hb Hγi
    ipureintro; exact ⟨srvKNOk_reg hk, hkr _ _ hkk⟩
  · iright
    iunfold memberKeepFTP
    iframe Hcf Hlc Hids
    iexists k
    iframe Hdur Hwal Hsp Hkb Hpend
    ipureintro; exact ⟨hk, hkk⟩

/-- **The crash handler's step on the slot** (P4-4, option 1): with the handler's later credit, the slot's crash
token and `crashed` of `L`, the slot opened (its content: `srvKeepInv_crash`, the later stripped by the handler's
credit), closed on its crashed side, and the content turned into `memberKeepS` (`memberKeepS_of_srvKeepAt`, by
one of the slot's two credits); the other credit is left for the crash law (`memberGen_crash.law`'s `£ 1`). -/
theorem memberKeepS_of_srvKeepInv (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (r γd : GName) (Sr : RaftState) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) (hkr : memberKrOk C.γk kr) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗ memberSlotIds C id γd L ∗
      srvKeepInv (lctx := lctx) { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
        γph γt L ∗
      crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γt ⊢ |={⊤}=>
      £ 1 ∗ memberKeepS C cfg id (memberKeepFOf C cfg id KeepB KeepBc) KeepB KeepBc L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro ⟨Hcf, Hlc, #Hids, #Hinv, #Hcr, Htk⟩
  imod srvKeepInv_crash (lctx := lctx) { C.γ with reg := r } id cfg.DataDir' γd Sr _ _ kr γph γt L ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hinv Hcr Htk with ⟨Hlc2, Hb⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hb with Hb
  icases Hb with ⟨%ph, -, Hat⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc2 with ⟨Hl1, Hl2⟩
  imodintro
  iframe Hl1
  iapply memberKeepS_of_srvKeepAt C cfg id r γd Sr KeepB KeepBc kr L ph hkr
  iframe Hcf Hl2 Hids Hat

/-- **The generation slot** (P4-16; decided by etcd-grove-03, `notes/etcd-crash-t7.md` § "P4-15"): allocated at
the start of generation `L`'s run with its `memberGen`; the boot opens it at the step that runs `hboot` and
allocates the keep slot `srvKeepInv` (at the generation's fresh registry `{ C.γ with reg := r }`, P4-23), and closes it at the booted arm with a later credit and the keep slot's crash
token; the crash handler opens it with its own token `token γh` and `crashed` of `L` and leaves both in it (the third
arm, the crashed side as `srvKeepInv`'s, P4-19: decided by etcd-grove-03), which a code step of `L` refutes with
`notCrashed`. The booted arm holds the run's token `token γb` (P4-19), which the run keeps until it boots, so
that its opening excludes that arm. (B4 S8, 2026-12-04) The booted arm also holds the member's facts
`memberSlotIds` (the keep slot's snapshot map the member's, its prefix's `idPfxInv` at the cluster's map, its node's
boot token), for the crash law of a first start (B4-F0). -/
def memberGenSlot (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (γh γb : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  inv memberGenN iprop(etcd_dist.memberGen C cfg id ∨
    (£ 1 ∗ token (GF := GF) γb ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (γph γt : GName),
      ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗
      srvKeepInv (lctx := lctx) { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
        γph γt L ∗ token (GF := GF) γt) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γh))

/-- **The crash handler's step on the generation slot** (P4-16): with the handler's later credit, the slot's
token `token γh`, the cluster's facts and `crashed` of `L`, the generation's keep `memberKeepS`, and the credit
back for the crash law. Unbooted (the slot holds `▷ memberGen`): `memberKeepS`'s pre-boot
case (the cluster's facts and `▷ memberGen`), the credit untouched. Booted: the slot's credit strips the later, then `memberKeepS_of_srvKeepInv`. -/
theorem memberKeepS_of_genSlot (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (γh γb : GName) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗ memberGenSlot C cfg id KeepB KeepBc γh γb L ∗
      crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γh ⊢ |={⊤}=>
      £ 1 ∗ memberKeepS C cfg id (memberKeepFOf C cfg id KeepB KeepBc) KeepB KeepBc L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  unfold memberGenSlot
  iintro ⟨Hcf, Hlc, #Hinv, #Hcr, Htk⟩
  iinv Hinv with Hs Hclose
  icases Hs with (Hg | ⟨Hl1, -, Hb⟩ | Htk2)
  · -- unbooted: the bare first keep
    imod Hclose $$ [Htk] with -
    · inext; iright; iright; iframe Hcr Htk
    imodintro
    iframe Hlc
    iunfold memberKeepS
    iright; iright
    iframe Hcf
    iexact Hg
  · -- booted: the slot's credit strips the later
    imod Hl1 with Hl1
    imod lc_fupd_elim_later (E := ⊤ \ ↑memberGenN) $$ Hl1 Hb with Hb
    icases Hb with ⟨%r, %γd, %Sr, %kr, %γph, %γt, %hkr, #Hids, #Hk, Ht⟩
    imod Hclose $$ [Htk] with -
    · inext; iright; iright; iframe Hcr Htk
    iapply memberKeepS_of_srvKeepInv C cfg id r γd Sr KeepB KeepBc kr γph γt L hkr
    iframe Hcf Hlc Hids Hk Hcr Ht
  · -- the handler's own token: impossible
    icases Htk2 with ⟨-, Htk2⟩
    imod Htk2 with Htk2
    iexfalso
    iapply token_exclusive (GF := GF) γh $$ Htk Htk2

end defs

section firstCrash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **B4-F's keep piece at `.first true true true`** (B4 S5): the cluster's facts, a later credit (both for the
restart crash law, which `memberKeepRK` carries: START HERE note 2 of `notes/etcd-crash-b4.md`) and the slot after
raft's durability moved, at a key `memberKrOk` to the cluster's KV names. -/
def memberKeepFT (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF),
    ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗
    srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
      (.first true true true))

/-- (hF0e S3b, 2026-12-07) **B4-F at `γi` pending** (route 2): a crash with the slot at `.first true true true` before
the first image is committed (`memberKeepFTP`) leaves a first start's leftovers. Proved by
`memberFirstCrashFTP_law_holds` (`MemberFirstFT.lean`). -/
abbrev memberFirstCrashFTP.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  memberFirstCrash.law C cfg id
    (fun L => iprop(∃ (r γd : GName) (kr : SrvKeepKey GF), memberKeepFTP C cfg id r γd KeepB kr L)) Q

/-- **B4-F, the `n = true` case** (B4 S5): `memberFirstCrash.law` at `memberKeepFT`, from the restart crash law
`memberKeepR_crash_law_holds` at the open backend keep (its hypotheses: the crash premise's W1 `hQ`, bbolt's `hA1`,
T10's `memberBackend.law` at `KeepB` `hB`), whose `memberGen` gives the target without the cluster's facts. -/
theorem memberFirstCrash_firstT_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hB : bkImage.memberBackend.law cfg id KeepB) (hFTP : memberFirstCrashFTP.law C cfg id KeepB Q) :
    memberFirstCrash.law C cfg id (memberKeepFT C cfg id KeepB KeepBc) Q := by
  intro L L' V' hL hL'
  have hR := memberKeepR_crash_law_holds C cfg id KeepB Q hQ hA1 hB L L' V' hL hL'
  have hP := hFTP L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepFT at Hk
  icases Hk with ⟨Hcf, Hlc2, %r, %γd, %Sr, %kr, %hkr, #Hids, Hk⟩
  ihave Hk : iprop(memberKeepRK C cfg id KeepB ⟨fl, lc', nh, gs, th, cr⟩ ∨
      memberKeepFTP C cfg id r γd KeepB kr ⟨fl, lc', nh, gs, th, cr⟩) $$ [Hcf Hlc2 Hk]
  · iapply (memberKeepRK_of_firstT C cfg id r γd Sr KeepB KeepBc kr ⟨fl, lc', nh, gs, th, cr⟩ hkr)
    isplitl [Hcf]
    · iexact Hcf
    isplitl [Hlc2]
    · iexact Hlc2
    iframe Hids
    iexact Hk
  icases Hk with (Hk | Hk)
  rotate_left
  · -- (hF0e S3b, 2026-12-07) the first image not committed yet: route 2, a first start's leftovers
    iapply hP $$ [Hk] Hlc Hcr Hrest Hic Hosi
    iexists r, γd, kr
    iexact Hk
  imod hR $$ Hk Hlc Hcr Hrest Hic Hosi with Hm
  iunfold etcd_dist.memberGen at Hm
  icases Hm with ⟨-, Hm⟩
  imodintro
  iexact Hm

/-- **B4-F's keep** (B4 S6): the cluster's facts, `memberKeep`'s later credit and the slot at a `.first` phase, at a
key `memberKrOk` to the cluster's KV names, with the member's facts the generation slot records (`memberSlotIds`,
B4 S8). -/
def memberKeepFF (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (n s e : Bool),
    ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗
    srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
      (.first n s e))

/-- **B4-F's keep before raft's durability moved** (B4 S6): `memberKeepFF` at `n = false`. -/
def memberKeepF0 (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (s e : Bool),
    ⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗
    srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
      (.first false s e))

/-- **B4-R's keep** (B4 S6): the cluster's facts and the slot at `.restart false _` (a restart before
`newRaftNode`), or the generation's untouched `memberGen` (the pre-boot case, P4-15). No credit: the pre-boot case
has none (`memberKeepS`'s third case). -/
def memberKeepRF (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗
    ((∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (o : Bool), ⌜memberKrOk C.γk kr⌝ ∗
      srvKeepAt { C.γ with reg := r } id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr
        (.restart false o)) ∨
     ▷ etcd_dist.memberGen C cfg id))

/-- **B4-F** (B4 S6): a crash of a first start, in a `.first` phase of its keep slot, leaves a first start's
leftovers (`memberFirstL`) or a restart's image. -/
abbrev memberFirstCrashF.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  memberFirstCrash.law C cfg id (memberKeepFF C cfg id KeepB KeepBc) Q

/-- **B4-F, the `n = false` case** (B4 S6; named law, unproved: `notes/etcd-crash-b4.md` §7): a crash of a first
start before raft's durability moved. -/
abbrev memberFirstCrashF0.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  memberFirstCrash.law C cfg id (memberKeepF0 C cfg id KeepB KeepBc) Q

/-- **B4-R** (B4 S6; named law, unproved: `notes/etcd-crash-b4.md` §3.4): a crash of a restart before
`newRaftNode`, or of a generation before its keep slot exists, leaves what the generation started from. -/
abbrev memberFirstCrashR.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  memberFirstCrash.law C cfg id (memberKeepRF C cfg id KeepB KeepBc) Q

/-- **B4-F from its `n = false` case** (B4 S6): the `n = true` case is `memberFirstCrash_firstT_law_holds` (the
phase rule gives `s = e = true`). (B4 S24) With the backend's first-phase law `memberBackendF.law` (proved for both
keeps), which F0's case `e = true` is to take the `db` file from (unused until F0 is proved). -/
theorem memberFirstCrashF_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hB : bkImage.memberBackend.law cfg id KeepB)
    (_hBF : bkImage.memberBackendF.law KeepB)
    (hF0 : memberFirstCrashF0.law C cfg id KeepB KeepBc Q) (hFTP : memberFirstCrashFTP.law C cfg id KeepB Q) :
    memberFirstCrashF.law C cfg id KeepB KeepBc Q := by
  intro L L' V' hL hL'
  have hT := memberFirstCrash_firstT_law_holds C cfg id KeepB KeepBc Q hQ hA1 hB hFTP L L' V' hL hL'
  have h0 := hF0 L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepFF at Hk
  icases Hk with ⟨#Hcf, Hlc2, %r, %γd, %Sr, %kr, %n, %s, %e, %hkr, #Hids, Hk⟩
  cases n with
  | false =>
    iapply h0 $$ [Hlc2 Hk] Hlc Hcr Hrest Hic Hosi
    iunfold memberKeepF0
    isplitr; · iexact Hcf
    isplitl [Hlc2]; · iexact Hlc2
    iexists r, γd, Sr, kr, s, e
    isplitr; · ipureintro; exact hkr
    iframe Hids
    iexact Hk
  | true =>
    cases s with
    | false =>
      simp only [srvKeepAt]
      icases Hk with ⟨%h, -⟩
      simp at h
    | true =>
    cases e with
    | false =>
      simp only [srvKeepAt]
      icases Hk with ⟨%h, -⟩
      simp at h
    | true =>
      iapply hT $$ [Hlc2 Hk] Hlc Hcr Hrest Hic Hosi
      iunfold memberKeepFT
      isplitr; · iexact Hcf
      isplitl [Hlc2]; · iexact Hlc2
      iexists r, γd, Sr, kr
      isplitr; · ipureintro; exact hkr
      iframe Hids
      iexact Hk

/-- **B4 from B4-F and B4-R** (B4 S6): P6's two B4 hypotheses at the fixed keep `memberKeepFOf` (the running first
generation's, with `memberKeep`'s facts and credit: `.first` phases by F, `.restart false _` by R) and the pre-boot
keep `memberKeepP` (by R). -/
theorem memberFirstCrash_split (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hF : memberFirstCrashF.law C cfg id KeepB KeepBc Q) (hR : memberFirstCrashR.law C cfg id KeepB KeepBc Q) :
    memberFirstCrash.law C cfg id (memberKeepFC C (memberKeepFOf C cfg id KeepB KeepBc)) Q ∧
    memberFirstCrash.law C cfg id (memberKeepP (GF := GF) C cfg id) Q := by
  constructor
  · intro L L' V' hL hL'
    have hF' := hF L L' V' hL hL'
    have hR' := hR L L' V' hL hL'
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL hL'
    subst hL hL'
    letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
    iintro Hk Hlc #Hcr Hrest Hic #Hosi
    iunfold memberKeepFC at Hk
    iunfold memberKeepFOf at Hk
    icases Hk with ⟨#Hcf, Hlc2, %r, %γd, %Sr, %kr, %ph, %hph, %hkr, #Hids, Hk⟩
    cases ph with
    | first n s e =>
      iapply hF' $$ [Hlc2 Hk] Hlc Hcr Hrest Hic Hosi
      iunfold memberKeepFF
      isplitr; · iexact Hcf
      isplitl [Hlc2]; · iexact Hlc2
      iexists r, γd, Sr, kr, n, s, e
      isplitr; · ipureintro; exact hkr
      iframe Hids
      iexact Hk
    | restart n o =>
      simp only [SrvKeepPh.preRaft] at hph
      subst hph
      iapply hR' $$ [Hk] Hlc Hcr Hrest Hic Hosi
      iunfold memberKeepRF
      isplitr; · iexact Hcf
      ileft
      iexists r, γd, Sr, kr, o
      isplitr; · ipureintro; exact hkr
      iexact Hk
    | stopped => simp [SrvKeepPh.preRaft] at hph
  · intro L L' V' hL hL'
    have hR' := hR L L' V' hL hL'
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL hL'
    subst hL hL'
    letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
    iintro Hk Hlc #Hcr Hrest Hic #Hosi
    iunfold memberKeepP at Hk
    icases Hk with ⟨#Hcf, Hg⟩
    iapply hR' $$ [Hg] Hlc Hcr Hrest Hic Hosi
    iunfold memberKeepRF
    isplitr; · iexact Hcf
    iright
    iexact Hg

end firstCrash

end memberCrash
end EtcdGrove
end Perennial
