/- Lean-first (no Rocq counterpart).

**DRAFT vocabulary of the one-spec plan** (`notes/etcd-one-spec-plan.md` §2, CS-2 2026-12-02): the data
directory's state `DataDir` a `NewServer` starts from (a fresh directory, or the image a crash left, at
`NewServer.specC`'s witnesses), the success post's keep row common to both arms (`srvKeepRow`: `specG_distK`'s
keep with AR-3's ties and T1's token), and the plan's step-1 scratch check: the keep row gives the stop's token
back, so the keep-mode built parts (`srvBuiltGK`, `srvBuiltRC … rnWalTokLK`) recombine into today's
(`srvBuiltG`, `srvBuiltR`): `srvBuiltGK_unkeep`, `srvBuiltRCK_unkeep`, `srvKeepRow_stop`. Definitions and pure
entailments only: no spec, axiom or proof of a spec. Used by the drafts `NewServerCanonical.lean` and
`ServeDistCanonical.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvSpine
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The data directory a `NewServer` starts from** (the plan's §2): fresh (`bootstrap`'s `!haveWAL` branch), or
the image a crash left (its `haveWAL` branch), at the witnesses of `srvCrashImageAt` (`NewServer.specC`'s binders:
the stopped incarnation's request names `ρo`, raft's state, the storage's contents, the backend's index, the
committed log, the backend's data, the membership and the storage registry). -/
inductive DataDir where
  | fresh
  | crash (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
      (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)

/-- **The keep row** (the plan's §2, one row for both arms): what the member's generation keeps of a successful
`NewServer` for its next crash, at the run's own names: T2's crash-aware invariant with its tokens and the stop's
token (`srvDurKeep`), the WAL area's invariant with its crash token (`srvWalKeep`, T1's token), the durable spine
`member/snap`, and the snapshot directory's crash token (`srvSnapKeep`). `NewServer.specG_distK`'s rows (D3-2/D3-3,
AR-3's ties `γrn.node = γ ∧ γrn.id = id`) as one definition. -/
def srvKeepRow (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(srvSnapKeep γ id dd ∗
    ∃ (νk : WalNamesK GF) (h : WalH GF) (cid : w64) (jd J : Fs.Ino),
      ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧
        h.dir = srvWalDirOf dd ∧ h.md = walMetaEnc id cid ∧ (dd, jd) ∈ h.R ∧
        (h.r, h.jr) ∈ h.R ∧ h.r ≠ dd ∧ IsUnder h.r h.dir⌝ ∗
      srvDurKeep γ id νk h ∗ srvWalKeep h ∗ osSpineDur jd [go!"member", go!"snap"] J)

end defs

/-! ## The partial keep row (CS-6): free of the file system extension's instances -/

section keepP
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (CS-6, 2026-12-02) **The partial keep row** a first start proves today (`NewServer.wp_proofGAtA_keeps`):
`srvKeepRow` without the durable spine `member/snap` and the root geometry `(dd, jd) ∈ h.R`, `(h.r, h.jr) ∈ h.R`,
`h.r ≠ dd`, `IsUnder h.r h.dir` (decision (B)), and with the WAL directory as the proof has it, `h.dir = wd` (the
caller's `cfg.DedicatedWALDir'`; `srvWalDirOf dd` waits for (B) too). `srvKeepRowP_row` gives `srvKeepRow` back
from the missing facts. -/
def srvKeepRowP (γ : SrvRaft) (id : w64) (dd wd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(srvSnapKeep γ id dd ∗
    ∃ (νk : WalNamesK GF) (h : WalH GF) (cid : w64),
      ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧ h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗
      srvDurKeep γ id νk h ∗ srvWalKeep h)

/-- (CS-13, 2026-12-02) **The keep row's missing facts at the WAL's own instances**: the root geometry of the run's
WAL `γrn.wal.h` (`srvKeepRow`'s) and the durable spine `member/snap` from the data directory's root, stated at the
WAL's file-extension instances, so that a first start without the program's instances (`wp_proofGAtA_keeps`) can
hand them on; `srvKeepRowP_rowG` gives `srvKeepRow` at the program's. -/
def srvKeepGeo (dd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(∃ (jd J : Fs.Ino), ⌜(dd, jd) ∈ γrn.wal.h.R ∧ (γrn.wal.h.r, γrn.wal.h.jr) ∈ γrn.wal.h.R ∧
      γrn.wal.h.r ≠ dd ∧ IsUnder γrn.wal.h.r γrn.wal.h.dir⌝ ∗
    (letI := γrn.wal.h.ext; letI := γrn.wal.h.semOk; letI := γrn.wal.h.has;
      osSpineDur jd [go!"member", go!"snap"] J))

/-- (CS-13) `srvKeepGeo` at a WAL handle equal to the run's. -/
theorem srvKeepGeo_eq (dd : GoString) (γrn : RNNames GF) (h : WalH GF) (e : γrn.wal.h = h) :
    srvKeepGeo dd γrn = iprop(∃ (jd J : Fs.Ino), ⌜(dd, jd) ∈ h.R ∧ (h.r, h.jr) ∈ h.R ∧ h.r ≠ dd ∧
      IsUnder h.r h.dir⌝ ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; osSpineDur jd [go!"member", go!"snap"] J)) := by
  subst e; rfl

/-- (CS-6) The partial keep row holds the run's stop token (the rest dropped: affine). -/
theorem srvKeepRowP_stop (γ : SrvRaft) (id : w64) (dd wd : GoString) (γrn : RNNames GF) :
    srvKeepRowP γ id dd wd γrn ⊢ token γrn.wal.stop := by
  unfold srvKeepRowP srvDurKeep
  iintro ⟨-, %νk, %h, %cid, %Hq, ⟨-, -, -, Hst⟩, -⟩
  obtain ⟨-, -, rfl, -⟩ := Hq
  iexact Hst

/-- (CS-6) **The WAL area's keep from an open share**: the share's persistent area facts (`walAreaOk`'s `walInv`
and `osSharedInv`) with the area's crash token are `srvWalKeep`; the share stays. -/
theorem storage_walOpen_keep [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (h : WalH GF) (q : Qp) :
    storage.walOpen h q ∗ (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ⊢
      storage.walOpen h q ∗ srvWalKeep h := by
  unfold storage.walOpen srvWalKeep
  iintro ⟨⟨Ho, #Ha, #Hl⟩, Hct⟩
  iframe Ho Ha Hl Hct
  unfold WalFs.walAreaOk
  icases Ha with ⟨#Hi, -, #Hs, -⟩
  iframe Hi Hs

/-- `rnWalTokL_keep` backwards: the stop's token and the keep-mode share give the loop's whole share. -/
theorem rnWalTokL_unkeep (γ : RNNames GF) (r : Loc) :
    token γ.wal.stop ∗ rnWalTokLK γ r ⊢ rnWalTokL γ r := by
  unfold rnWalTokL rnWalTokLK
  iintro ⟨Hs, H1, H2⟩
  iframe Hs H1 H2

/-- `srvBuiltG_keep` backwards: the stop's token and the keep-mode built part give `srvBuiltG`. -/
theorem srvBuiltGK_unkeep (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    token γn.wal.stop ∗ srvBuiltGK on s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N ⊢
      srvBuiltG on s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N := by
  unfold srvBuiltGK srvBuiltG
  iintro ⟨Hs, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, Hwtl, Hrest⟩
  ihave Hwtl := rnWalTokL_unkeep (GF := GF) γn (srvRAddr s) $$ [Hs Hwtl]
  · iframe Hs Hwtl
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hwtl Hrest

/-- The restart's built part in keep mode recombines into `srvBuiltR` with the stop's token. -/
theorem srvBuiltRK_unkeep (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    token γn.wal.stop ∗ srvBuiltRC .off s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLK γn (srvRAddr s)) ⊢
      srvBuiltR s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N := by
  unfold srvBuiltR srvBuiltRC
  iintro ⟨Hs, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, Hwtl, Hrest⟩
  ihave Hwtl := rnWalTokL_unkeep (GF := GF) γn (srvRAddr s) $$ [Hs Hwtl]
  · iframe Hs Hwtl
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hwtl Hrest

/-- (CS-23, 2026-12-02) **The restart's built part in keep mode**: `srvBuiltR` with the loop's WAL share in keep
mode (`rnWalTokLK`, the stop's token left out: the keep's), as `srvBuiltGK` is `srvBuiltG`'s. `srvBuiltRK_unkeep`
gives `srvBuiltR` back with the stop's token. -/
abbrev srvBuiltRK (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) : IProp GF :=
  srvBuiltRC .off s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N (rnWalTokLK γn (srvRAddr s))

/-- (CS-23) **The WAL area's persistent facts** (`srvWalKeep` without the area's crash token): the area's invariant
and the shared mode's, which an open share holds (`storage_walOpen_area`). -/
def srvWalArea (h : WalH GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walInv (W := h.W) walCodec walSrvMr h.R h.jr h.r ∗ Fs.osSharedInv h.R)

/-- (CS-23) The open share's area facts (`storage_walOpen_keep` without the crash token); the share stays. -/
theorem storage_walOpen_area (h : WalH GF) (q : Qp) :
    storage.walOpen h q ⊢ storage.walOpen h q ∗ srvWalArea h := by
  unfold storage.walOpen srvWalArea
  iintro ⟨Ho, #Ha, #Hl⟩
  iframe Ho Ha Hl
  unfold WalFs.walAreaOk
  icases Ha with ⟨#Hi, -, #Hs, -⟩
  iframe Hi Hs

/-- (CS-23) The area's facts with its crash token are `srvWalKeep`. -/
theorem srvWalArea_keep (h : WalH GF) :
    srvWalArea h ∗ (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ⊢
      srvWalKeep h := by
  unfold srvWalArea srvWalKeep
  iintro ⟨⟨Hi, Hs⟩, Hc⟩
  iframe Hi Hs Hc

/-- (CS-23, 2026-12-02) **What a restart keeps for its next crash, at the image's instances** (`wp_proofRAt_keeps`):
the raw pieces of the keep row's raft and WAL parts, generic in what the image's vacancy carries at its arm (`ct`)
and in `bootstrap`'s relay at the WAL's area (`Kw`): T2's crash-aware invariant at the run's names, its token, `ct`
at the node's arm, the stop's token, the WAL area's facts, and the relay at the opened WAL's area. At a crash image
(`ct := nodeCrashTok γ.cl id`, the relay `srvCrashRows`'s) they are `srvKeepRowP`'s raft and WAL parts. -/
def srvKeepRaw (γ : SrvRaft) (id : w64) (wd : GoString) (ct : CrashNames → IProp GF)
    (Kw : WalA GF → IProp GF) (γrn : RNNames GF) : IProp GF :=
  letI := srvStor (GF := GF) γ
  iprop(∃ (cid : w64), ⌜γrn.node = γ ∧ γrn.id = id ∧ γrn.wal.h.dir = wd ∧
      γrn.wal.h.md = walMetaEnc id cid⌝ ∗
    rnDurInvK γ id γrn.walK γrn.wal.h ∗ token γrn.walK.tk ∗ ct γrn.walK.x ∗ token γrn.walK.ν.stop ∗
    srvWalArea γrn.wal.h ∗ Kw γrn.wal.h.toWalA)

/-- (CS-23) The raw keep holds the run's stop token and `ct` at some arm (the rest dropped: affine). -/
theorem srvKeepRaw_stop (γ : SrvRaft) (id : w64) (wd : GoString) (ct : CrashNames → IProp GF)
    (Kw : WalA GF → IProp GF) (γrn : RNNames GF) :
    srvKeepRaw γ id wd ct Kw γrn ⊢ token γrn.wal.stop ∗ ∃ x, ct x := by
  unfold srvKeepRaw
  iintro ⟨%cid, -, -, -, Hct, Hst, -, -⟩
  iframe Hst
  iexists _; iexact Hct

end keepP

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (CS-6) **The partial keep row with the missing facts is the keep row**: what decision (B) will supply (the WAL
directory's place in `dd`, the root geometry, the spine). -/
theorem srvKeepRowP_row (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) (jd J : Fs.Ino) :
    srvKeepRowP γ id dd (srvWalDirOf dd) γrn ∗
      ⌜(dd, jd) ∈ γrn.wal.h.R ∧ (γrn.wal.h.r, γrn.wal.h.jr) ∈ γrn.wal.h.R ∧ γrn.wal.h.r ≠ dd ∧
        IsUnder γrn.wal.h.r γrn.wal.h.dir⌝ ∗
      osSpineDur jd [go!"member", go!"snap"] J ⊢
      srvKeepRow γ id dd γrn := by
  unfold srvKeepRowP srvKeepRow
  iintro ⟨⟨Hsk, %νk, %h, %cid, %Hq, Hdk, Hwk⟩, %Hg, Hsp⟩
  obtain ⟨Hn, Hi, Hk, rfl, Hd, Hm⟩ := Hq
  iframe Hsk
  iexists νk, γrn.wal.h, cid, jd, J
  iframe Hdk Hwk Hsp
  ipureintro; exact ⟨Hn, Hi, Hk, rfl, Hd, Hm, Hg⟩

/-- (CS-13) **The partial keep row with the facts at the WAL's instances is the keep row** (`srvKeepRowP_row`, the
spine moved to the program's instances by `osSpineDur_inst`). -/
theorem srvKeepRowP_rowG (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) :
    srvKeepRowP γ id dd (srvWalDirOf dd) γrn ∗ srvKeepGeo dd γrn ⊢ srvKeepRow γ id dd γrn := by
  unfold srvKeepGeo
  iintro ⟨Hk, %jd, %J, %Hg, Hsp⟩
  have e := osSpineDur_inst (GF := GF) γrn.wal.h.ext ‹_› γrn.wal.h.semOk ‹_› γrn.wal.h.has ‹_›
    jd [go!"member", go!"snap"] J
  iapply srvKeepRowP_row γ id dd γrn jd J
  iframe Hk
  isplitr
  · ipureintro; exact Hg
  rw [← e]; iexact Hsp

/-- **The scratch check's first half** (the plan's §5 step 1): the keep row holds the run's stop token, which can be
split back out (the rest dropped: affine), and raft's crash token of the member's vacancy (`specC`'s
`∃ x, nodeCrashTok γ.cl id x`), and the snapshot directory's (`srvSnapKeep`). -/
theorem srvKeepRow_stop (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) :
    srvKeepRow γ id dd γrn ⊢
      token γrn.wal.stop ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep γ id dd := by
  unfold srvKeepRow srvDurKeep
  iintro ⟨Hsk, %νk, %h, %cid, %jd, %J, %Hq, ⟨-, -, Hct, Hst⟩, -, -⟩
  obtain ⟨-, -, rfl, -⟩ := Hq
  iframe Hst Hsk
  iexists _; iexact Hct

end defs2

end EtcdGrove
end Perennial

end
