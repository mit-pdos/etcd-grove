/- Lean-first (no Rocq counterpart).

# A member's keep pieces fixed to the server's keep slot (P4-2, `notes/etcd-crash-t7.md` § "P4-2")

P4's gap 2 (§ "P4-1"): `member_crash_boot` quantified the keep pieces `KeepF KeepB KeepBc` with nothing tying them
to what `NewServer` builds. Here they are tied to the etcdserver-level slot `srvKeepAt` (`SrvKeep.lean`):

* `memberKbOf`/`memberKbcOf`: the slot's open/closed backend keeps at a member: the restart's facts at the run's
  names, the backend's open record (`dbCrashKeep`, open keep only) and T10's piece (`KeepB`/`KeepBc`, still
  abstract: T10's concrete keeps). So `srvKeepAt`'s `.restart true _`/`.stopped` phases are `memberKeepR`/`memberKeepRc`.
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
run's names, the backend's open record and T10's open piece `KeepB L k`. -/
def memberKbOf (id : w64) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) (k : SrvKN GF) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(etcdstart.memberRestartFacts k.γ k.ρo id ∗ backend.dbCrashKeep k.γb k.i0 k.Dl k.Dn ∗ KeepB L k)

/-- The slot's closed backend keep at member `id` (`srvKeepAt`'s `Kbc`): the restart's facts and T10's closed
piece `KeepBc L k`. -/
def memberKbcOf (id : w64) (KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF)
    (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(etcdstart.memberRestartFacts k.γ k.ρo id ∗ KeepBc L k)

/-- **The keep before raft's durability, fixed** (B4 §6.2; P4-5: a restart's before `newRaftNode` too): the slot's
content at one of its phases before raft's state moved (`SrvKeepPh.preRaft`: the `.first` phases and
`.restart false _`), at the member's raft names `C.γ`, data directory `cfg.DataDir'` and the backend keeps above,
at some snapshot map `γd`, restart raft state `Sr` and key `kr` (the generation's: fixed per run, so not
parameters of a keep shared by every generation). B4 (`memberFirstCrash.law`) is its crash law. -/
def memberKeepFOf (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(∃ (γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (ph : SrvKeepPh), ⌜ph.preRaft⌝ ∗
    srvKeepAt C.γ id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr ph)

/-- **The slot's content is `memberKeepS`** at the fixed pieces: `.first` phases and `.restart false _` are
`KeepF`, `.restart true true` is `memberKeepR` (open backend), `.restart true false` and `.stopped` are
`memberKeepRc` (closed backend). -/
theorem memberKeepS_of_srvKeepAt (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (γd : GName) (Sr : RaftState) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (L : GooseLocalGS GF) (ph : SrvKeepPh) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗
      srvKeepAt C.γ id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr ph ⊢
    memberKeepS C cfg id (memberKeepFOf C cfg id KeepB KeepBc) KeepB KeepBc L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro ⟨Hcf, Hlc, Hk⟩
  iunfold memberKeepS
  cases ph with
  | first n s e =>
    ileft
    iunfold memberKeep
    iframe Hcf Hlc
    ileft
    iunfold memberKeepFOf
    iexists γd, Sr, kr, .first n s e
    iframe Hk
    ipureintro; trivial
  | restart n o =>
    cases n with
    | false =>
      ileft
      iunfold memberKeep
      iframe Hcf Hlc
      ileft
      iunfold memberKeepFOf
      iexists γd, Sr, kr, .restart false o
      iframe Hk
      ipureintro; rfl
    | true =>
    cases o with
    | true =>
      ileft
      iunfold memberKeep
      iframe Hcf Hlc
      iright
      simp only [srvKeepAt, ite_true]
      icases Hk with ⟨%k, ⟨%hk, -⟩, ⟨Hdur, Hwal⟩, Hsnap, Hsp, Hkb⟩
      iunfold memberKbOf at Hkb
      icases Hkb with ⟨Hrf, Hdb, Hb⟩
      iunfold memberKeepR
      iexists k
      iframe Hrf Hdur Hwal Hdb Hsnap Hsp Hb
      ipureintro; exact hk
    | false =>
      iright
      iframe Hcf Hlc
      simp only [srvKeepAt, Bool.false_eq_true, ite_false, ite_true]
      icases Hk with ⟨%k, ⟨%hk, -⟩, ⟨Hdur, Hwal⟩, Hsnap, Hsp, Hkb⟩
      iunfold memberKbcOf at Hkb
      icases Hkb with ⟨Hrf, Hb⟩
      iunfold memberKeepRc
      iexists k
      iframe Hrf Hdur Hwal Hsnap Hsp Hb
      ipureintro; exact hk
  | stopped =>
    iright
    iframe Hcf Hlc
    simp only [srvKeepAt]
    icases Hk with ⟨%k, ⟨%hk, -⟩, Hdur, Hwal, Hsnap, Hsp, Hkb⟩
    iunfold memberKbcOf at Hkb
    icases Hkb with ⟨Hrf, Hb⟩
    iunfold memberKeepRc
    iexists k
    iframe Hrf Hdur Hwal Hsnap Hsp Hb
    ipureintro; exact hk

/-- **The crash handler's step on the slot** (P4-4, option 1): with the handler's later credit, the slot's crash
token and `crashed` of `L`, the slot opened (its content: `srvKeepInv_crash`, the later stripped by the handler's
credit), closed on its crashed side, and the content turned into `memberKeepS` (`memberKeepS_of_srvKeepAt`, by
one of the slot's two credits); the other credit is left for the crash law (`memberGen_crash.law`'s `£ 1`). -/
theorem memberKeepS_of_srvKeepInv (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (γd : GName) (Sr : RaftState) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
    memberClusterFacts C ∗ £ 1 ∗
      srvKeepInv (lctx := lctx) C.γ id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr γph γt L ∗
      crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γt ⊢ |={⊤}=>
      £ 1 ∗ memberKeepS C cfg id (memberKeepFOf C cfg id KeepB KeepBc) KeepB KeepBc L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro ⟨Hcf, Hlc, #Hinv, #Hcr, Htk⟩
  imod srvKeepInv_crash (lctx := lctx) C.γ id cfg.DataDir' γd Sr _ _ kr γph γt L ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hinv Hcr Htk with ⟨Hlc2, Hb⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hb with Hb
  icases Hb with ⟨%ph, -, Hat⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc2 with ⟨Hl1, Hl2⟩
  imodintro
  iframe Hl1
  iapply memberKeepS_of_srvKeepAt C cfg id γd Sr KeepB KeepBc kr L ph
  iframe Hcf Hl2 Hat

end defs

end memberCrash
end EtcdGrove
end Perennial
