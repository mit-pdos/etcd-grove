/- Lean-first (no Rocq counterpart).

**`ImgR`'s fresh code handles and the image determinacy at the real member** (zeldovich-4 T2, 2026-12-12; v6.1 X04:
"choose both fresh code handles once"; inventory rows W18, D19, D34; ledger 2026-12-12 "ImgR's fresh code handles
W18/D19 and the image determinacy D34"). Defs tier: definitions and lemmas; no proof of a Go function, no statement
of another module edited.

* `walCodeOR` (W18, I-W): the code's handle on the **open** WAL store at the Go handle `h` (`*wal.WAL`, what `Create`
  returned at a first start, `bootstrap.go:894`, and what the restart's open leaves, `storeR_handleStep`), the open twin
  of the restart's closed handle `WalKeepR.walCodeRC`. The store's invariant `storeInvR` is the one owner of the history,
  the area's crash token and the store's half of the pin, at both disk states; code holds persistent identity (the
  invariant, the area's persistent part, the history record) and its halves (the abstract state's, the pin's at the
  open tie). No phase flag and no crash right in it. The incarnation is not exposed by the row (`CodeW` hides it too):
  the pin's two halves agree at every use (`ghostVar_agree`), so the store's step finds the same incarnation the code
  opened. `codeWFM` is `ImgR.CodeWF` at the member's names (its cluster and snapshot location, `X04.codeW`'s).
* `codeDFB` (D19, I-B): the code's handle on the **born** data store at its `run` phase and the backend record `bk`
  (`bootstrapBackend`'s, `bootstrap.go:103`): the store's invariant `dataStoreB` (persistent; the store's crash token
  `tokD = dataTokB` is not in it, it stays with the member's keep: crash rights are held by the member throughout), code's
  half of the store's phase at `run`, the running backend's registry pin and the backend's persistent handles
  (`bkHandleHoU`, the open token being the server's). The restart's `CodeDB` is the same row at `rest`.
  First-write and first-apply exclusions are derived separately: an apply (`raft.go:252`) runs through the data store's
  `run` steps, which need this phase half, which only the handover makes; a `Save` (`raft.go:269-276`) runs through the
  WAL store's steps, which need `walCodeOR`'s pin half at the open tie. Neither is read off the other.
  `codeDFM` is `ImgR.CodeDF` at the member's names (`X04`'s `CodeDB` arguments).
* `srvImageM_hDet` (D34, I-S): two backends certified by `srvImageM γ` at one index agree on `dataOf` (`skel/Maps.lean`:
  the index and the pre-image flag), the born store's crash law's `hDet` at `eqD := (dataOf · = dataOf ·)`
  (`X04.sameImage`). K1's equality only: the physical image and the actual inode are untouched (the crash law keeps
  them). Ported from zeldovich-codex-1's `V5Checks.crash_hDet` (`/shared/tmp/zeldovich-codex-1/V5Checks.lean`, after
  zeldovich-agy-1's v4 check); no encoding-injectivity assumption.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## W18: the WAL's open code handle -/

section wal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

open WalKeepR in
/-- **The code's handle on the open WAL store** (I-W; W18): the store's invariant `storeInvR a γw cl sd` (the one
owner, at both disk states), the area's persistent part `walAreaKeepU ℓ a`, the store's record of its history at rest
`histAtR`, code's half of the abstract state, and code's half of the pin at the open tie of a WAL handle `wh` over the
area `a` whose Go pointer is `h` (`storeR_handleStep`'s post). Persistent but for the two halves; no crash right. -/
def walCodeOR (ℓ : WalU.WalLoc) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (sloc : Option GName) (h : Loc) : IProp GF :=
  iprop(∃ (a : WalA GF) (wh : WalH GF), ⌜wh.toWalA = a ∧ wh.w = h⌝ ∗
    storeInvR a γw cl nid sd sloc ∗ WalU.walAreaKeepU ℓ a ∗ (∃ Hs0 : WalHist, □ histAtR γw Hs0) ∗
    (∃ w : Robust.WalAbs, walAbsU (GF := GF) γw (1 : Qp).half w) ∗
    ghostVar (GF := GF) (WalU.auxOf γw).2.1 (1 : Qp).half
      ((wh.γ.inc, some (wh.γ.inc, wh.γh, wh.md)) : PinR))

end wal

section walM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`ImgR.CodeWF` at a member** (I-W; W18): `walCodeOR` at the generation's heap in the deployment's context, the
member's WAL location `ℓ`, cluster `cl` and raft id `nid` (`storeInvR`'s, as `X04.codeW`), with the store's certificates at the data store's floor `γf` and the
member's snapshot location `γsd` (`bkImage.srvSnapSd γsd γf`, as the restart's `X04.codeW`; the store's `sloc` is
`some γsd`, WAL lead 12). -/
def codeWFM (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (γsd : GName) (L : GooseLocalGS GF) (γw γf : GName) (h : Loc) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  walCodeOR ℓ γw cl nid (bkImage.srvSnapSd γsd γf) (some γsd) h

open WalKeepR in
/-- (I-W; WAL lead 19, ledger "W02's `hWh` realized at the member") **The lend's fresh records unfold to the store's
records** `sdAtR`, `storeBindR` and `allocatedR` (the give's `WalU.w33SlotsU_fresh`). -/
theorem freshRecU_recs (L : GooseLocalGS GF) (γw γsd γf : GName) (νk : WalNamesK GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    WalU.freshRecU (GF := GF) γw γsd γf νk ⊢ sdAtR γw γsd γf ∗ storeBindR γw νk.γc νk.x ∗ allocatedR γw := by
  iintro #H
  iunfold WalU.freshRecU at H
  icases H with ⟨#Hb, %γt, %γa, #Hh, #Ha⟩
  isplitr
  · iunfold sdAtR; iexists νk.γc, (0 : GName) :: (0 : GName) :: νk.x.toList; iexact Hb
  isplitr
  · iunfold storeBindR; iexists γsd, γf, 0, 0; iexact Hb
  iunfold allocatedR
  iexists [], RaftState.init, γt, γa, νk.γs
  iunfold histRecR
  iframe Hh Ha

open WalKeepR in
/-- **W18', `ImgR.CodeWF` at a member's first start** (I-W; WAL lead 19, ledger "W02's `hWh` realized at the member",
after lead 15's "P1 fails at `storeInvR`'s allocation"): no `storeInvR` exists before the first `Save`, so the fresh
handle is the lent store's own records: the WAL handle at the Go pointer `h` (`walHandleHoU`, the store `γw`'s), and,
at raft's deposit `νk` and the lent WAL `wh` (the lender's arm B), the store's binding to the snapshot directory `γsd`
at the floor `γf`, its binding to `νk`'s commit bound and crash names, its allocated history, the area's persistent
part, the generation's live WAL pin at `(γw, νk.ν.cm, νk.γc)` (WAL lead 84: `walPinK`, was its projection `walPinF`),
raft's handed mark and the lend record at `νk` (`depRecU`, which ties `νk.ν.cm` to the started node's log). Persistent. These are `seamQo`/`seamQs`'s
records at `(νk, wh)`; that `νk` and `wh` are the started node's (`γrn.walK`, `γrn.wal.h`) is `freshSeam.law`'s
caller tie, not this handle's. -/
def codeWFL (ℓ : WalU.WalLoc) (γsd : GName) (L : GooseLocalGS GF) (γw γf : GName) (h : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(WalU.walHandleHoU ℓ γw h ∗ ∃ (νk : WalNamesK GF) (wh : WalH GF),
    sdAtR γw γsd γf ∗ storeBindR γw νk.γc νk.x ∗ allocatedR γw ∗ WalU.walAreaKeepU ℓ wh.toWalA ∗
    walPinK γf γw νk.ν.cm νk.γc ∗ walHandedK νk γw wh.md ∗ WalU.depRecU γw νk)

instance codeWFL_persistent (ℓ : WalU.WalLoc) (γsd : GName) (L : GooseLocalGS GF) (γw γf : GName) (h : Loc) :
    Persistent (codeWFL (G := G) ℓ γsd L γw γf h) := by
  unfold codeWFL; infer_instance

end walM

/-! ## D19: the data store's run code handle -/

section data
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The code's handle on the born data store at `run`** (I-B; D19): the store's invariant `dataStoreB` at the names
`g` (persistent; the crash token `token g.γt` is not here: the member keeps it), code's half of the store's phase at
`run` at the running backend's pin `r` (ledger "the running backend's pin in the view", data-r5 lead 8: the body's
`run` arm holds its registry entry at the same `r`), and the backend record `bk`'s persistent handles at some backend
names `γB` (`bkHandleHoU`). The restart's `CodeDB` is the same row at `rest`, without the backend. -/
def codeDFB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (bk : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (g : DataGB) (r : GName × Fs.Ino × Option Nat × GName) (γB : backend.BNames) (u : Nat),
    dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.run u r) ∗ bkHandleHoU bk γB)

/-- **`ImgR.CodeDF` at a member** (I-B; D19): `codeDFB` at the member's data names, image and `eqD`, with the WAL's
commit lower bounds at the floor `γf` (the restart's `CodeDB` arguments in `X04.extra`). -/
def codeDFM (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (lb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) (bk : Loc) : IProp GF :=
  codeDFB c img eqD L γd γf (lb L γf) bk

/-- The code's handle gives the store's persistent part (what the store's steps open). -/
theorem codeDFB_store (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (bk : Loc) :
    codeDFB c img eqD L γd γf WLb bk ⊢
      ∃ g : DataGB, dataStoreB c img eqD L g γd γf WLb ∗ codeDFB c img eqD L γd γf WLb bk := by
  iintro H
  iunfold codeDFB at H
  icases H with ⟨%g, %r, %γB, %u, #Hs, Hv, Hb⟩
  iexists g
  iframe Hs
  iunfold codeDFB
  iexists g, r, γB, u
  iframe Hs Hv Hb

end data

/-! ## D34: the image determines `dataOf` -/

section hdet
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A backend with the auth buckets of some auth state is not a pre-image (`bkPreImageU`): its `"auth"` bucket holds
the revision key. -/
theorem not_bkPreImageU_of_authBucketsAt {st : auth.AuthState} {D : backend.Data}
    (ha : authBucketsAt st D) : ¬ bkPreImageU D := by
  intro hpre
  have hrev := ha.1.2.2.1
  unfold authDataOf at hrev
  have hmeta_ne : go!"auth" ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName := by
    decide
  rcases hpre with rfl | rfl
  · simp [GMap.lookup_empty] at hrev
  · simp [GMap.lookup_insert_eq_iff, Ne.symm hmeta_ne, GMap.lookup_empty] at hrev

/-- `encMeta i` decodes back to `i` under `metaIdx`. -/
theorem metaIdx_of_encMeta {D : backend.Data} {i : w64}
    (h : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i) :
    metaIdx D = i := by
  unfold metaIdx
  rw [h]
  unfold encMeta
  by_cases hi : i = 0#64
  · subst hi; simp
  · simp [hi, List.take_of_length_le (Nat.le_of_eq (u64Be_length i)), beToU64_u64Be]

/-- (I-S; D34) **`hDet` at the member's image**: two backends certified by `srvImageM γ` at one index have the same
`dataOf` (K1's view). The born store's crash law (`dataStoreB_crash`'s `hDet`) takes it at `eqD := (dataOf · = dataOf ·)`.
(T1 round 5) kveq-data's `srvImageM_dataOf_det` (`skel/DataStoreKB.lean`) is the same statement; this is its name here. -/
theorem srvImageM_hDet (γ : SrvRaft) :
    ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), srvImageM (GF := GF) γ k D1 -∗
      srvImageM γ k D2 -∗ ⌜dataOf D1 = dataOf D2⌝) :=
  srvImageM_dataOf_det γ

end hdet

end Skel
end etcd_dist
end EtcdGrove
end Perennial
