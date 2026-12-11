/- Lean-first (no Rocq counterpart).

**The unborn WAL store's realization** (milestone 1, row C1 of `notes/crash-dev/obligations.md`; d4 hSC, 2026-12-11;
design `notes/crash-dev/design.md` §3 "the unborn representation", Task 1's findings F1-F5,
`/shared/tmp/etcd-grove-d4/hsc/m1-walu-handoff.md`). The skeleton's `WalUI` (`skel/Specs/BootOps.lean`), the WAL at rest
`RestW`, and the pre-handover part `PreW` (`skel/FacadeImage.lean`), for the member whose WAL directory is `dir`.

* **At rest** (`walRestW dir L w`, I-W/I-F; `wal.go:102-283`, `unsaved.go:105-120`): an area `a` of generation `L` at
  `dir` (the file system does not fail on it, F3: `FsNoErr`, the deployment's `etcdFsNoErr`), its exclusive rows
  (`walAreaFreshAK`), its persistent invariants (`walAreaInv`), its crash token, and the WAL's closed representation
  `walRestRep a w`: at `none` no WAL, or a blank one, named or not, **clean** (F1: `Discard`'s rename and `Create`'s
  rename may be lost or kept by a crash, `unsaved.go:114-117`, `wal.go:227-269`); at `made md [] 0` a blank WAL, clean,
  of metadata `md`. No other state: milestone 1 has no `Save` (I-F), so no torn WAL (area D) either.
* **Running** (`storeInv`): the invariant `walStoreUN` holds the store's half of `walAbsU γw`, the WAL's representation
  `walRunRep` (the rest one, or after `Create`'s commit the WAL open as `h`, `walHistH h [] true`), the area's crash token,
  and two phase bits: `seen` (half `γs`: `Exist` answered `true`, so a WAL is there, `bootstrap.go:75-89`) and `handed`
  (half `γc`: `Create` committed and handed the client the mark `walHandedU`, `wal.go:279-283`); after a crash, the crash
  token `token γt` (`PreW`) closes it.
* **Auxiliary names from `γw`** (a realization choice, no statement change): `WalUI` indexes everything by `γw`, the name
  of `walAbsU`'s ghost variable; the store's other names `γt`, `γs`, `γc` are read off it (`auxOf γw`, through
  `Nat.unpair`), and the allocation (`walU_alloc`) picks `γw` among the infinitely many names that encode them
  (`ghostVar_alloc_strong`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs
open Perennial.EtcdGrove.Robust (WalAbs walRepC walAreaInv walAbsCrash)

/-! ## Auxiliary names -/

/-- The code of the auxiliary names `x` at the index `k` (an injective map into the names). -/
def auxCode (x : GName × GName × GName) (k : Nat) : GName := (Pos.Countable.encode (x, k)).toNat

theorem auxCode_inj {x y : GName × GName × GName} {k l : Nat} (h : auxCode x k = auxCode y l) : x = y ∧ k = l := by
  have h1 : (x, k) = (y, l) := Pos.encode_inj (Pos.Pos_toNat_inj h)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- The names that encode the auxiliary names `x`: infinitely many (`encodes_infinite`). -/
def encodes (x : GName × GName × GName) (γw : GName) : Prop := ∃ k, γw = auxCode x k

open Classical in
/-- The auxiliary names a store's name `γw` encodes: the crash token's, the seen bit's, the handed bit's. -/
def auxOf (γw : GName) : GName × GName × GName :=
  if h : ∃ x, encodes x γw then Classical.choose h else (0, 0, 0)

theorem auxOf_of_encodes {x : GName × GName × GName} {γw : GName} (h : encodes x γw) : auxOf γw = x := by
  have he : ∃ x, encodes x γw := ⟨x, h⟩
  unfold auxOf
  rw [dite_eq_left_of_eq_true (eq_true he)]
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := Classical.choose_spec he
  exact (auxCode_inj (hl.symm.trans hk)).1

theorem encodes_infinite (x : GName × GName × GName) : PredInfinite (encodes x) := by
  intro xs
  refine Classical.byContradiction fun hne => ?_
  have hsub : ((List.range (xs.length + 1)).map (auxCode x)) ⊆ xs := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact Classical.byContradiction fun hn => hne ⟨_, ⟨k, rfl⟩, hn⟩
  have hnd : ((List.range (xs.length + 1)).map (auxCode x)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.nodup_range.imp fun {a b} hab e => hab (auxCode_inj e).2
  have := List.Nodup.length_le_of_subset hnd hsub
  simp at this
  omega

/-! ## The representations -/

section reps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The WAL at rest over the area `a`** (I-W, I-F; see the file header): at `none` no WAL or a blank clean one
(`walRepC`'s first arm); at `made md [] 0` a blank clean WAL of metadata `md`; nothing else (no `Save` in milestone 1). -/
def walRestRep (a : WalA GF) : WalAbs → IProp GF
  | .none => walRepC a .none
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        ⌜walNoSaveD d ∧ d.metadata = md⌝)
  | .made _ (_ :: _) _ => iprop(False)

/-- **The running store's representation** (I-W, I-F): the rest one, or, at `made md [] 0`, the WAL open as `h` at
`Create`'s empty history (`wal.go:279-283`: `walHistH h [] true`, clean). With the seen bit `b`: when set, a WAL is
there (`walDirIsI … (some d)`: `Exist`'s `true` under F3). -/
def walRunRep (a : WalA GF) (b : Bool) : WalAbs → IProp GF
  | .none => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
        (⌜o = none⌝ ∨ WalFs.walCleanI a.dir i) ∗ ⌜b = true → o ≠ none⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          ⌜walNoSaveD d ∧ d.metadata = md⌝) ∨
        (∃ h : WalH GF, walHistH h [] true ∗ WalFs.walCleanI a.dir h.γ.inc ∗
          ⌜h.toWalA = a ∧ h.md = md ∧ ∃ id cid : w64, md = walMetaEnc id cid⌝)))
  | .made _ (_ :: _) _ => iprop(False)

instance walRestRep_timeless (a : WalA GF) (w : WalAbs) : Timeless (walRestRep a w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRep, walRepC] <;> infer_instance

instance walRunRep_timeless (a : WalA GF) (b : Bool) (w : WalAbs) : Timeless (walRunRep a b w) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRunRep] <;> infer_instance

/-- The rest representation is a running one with the seen bit clear. -/
theorem walRunRep_of_rest (a : WalA GF) (w : WalAbs) : walRestRep a w ⊢ walRunRep a false w := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRep, walRunRep, walRepC]
    iintro ⟨%i, %o, Hd, %ho, Hc⟩
    iexists i, o
    iframe Hd Hc
    ipureintro; exact ⟨ho, fun h => by cases h⟩
  · simp only [walRestRep, walRunRep]
    iintro ⟨%hm, H⟩
    isplitr
    · ipureintro; exact hm
    ileft; iexact H
  · simp only [walRestRep, walRunRep]
    iintro H; iexact H

/-- **The area's at-rest rows** (`walAreaFreshAK`'s, the area invariants, the crash token) at `dir`, with F3. -/
def walAreaRest (a : WalA GF) (dir : GoString) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(⌜a.dir = dir ∧ Fs.FsNoErr⌝ ∗ walAreaInv a ∗ walAreaFreshAK a dir ∗ WalFs.walCrashTok)

/-- **The WAL at rest in generation `L`** (`ImgR.RestW`; I-W, I-F; see the file header). -/
def walRestW (dir : GoString) (w : WalAbs) : IProp GF :=
  iprop(∃ a : WalA GF, walAreaRest a dir ∗ walRestRep a w)

/-! ## The store -/

/-- The store's namespace (disjoint from `memberUN`, `freshCellN`). -/
abbrev walStoreUN : Namespace := nroot .@ "etcdWalStoreU"

/-- **The store's body** (see the file header): the store's half of the abstract state, the representation at the seen
bit `b`, the area's crash token, the two bits' halves, and the handed bit's fact (`c`: the state is created). -/
def storeBody (a : WalA GF) (γw : GName) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (w : WalAbs) (b c : Bool), walAbsU (GF := GF) γw (1 : Qp).half w ∗ walRunRep a b w ∗ WalFs.walCrashTok ∗
    ghostVar (auxOf γw).2.1 (1 : Qp).half b ∗ ghostVar (auxOf γw).2.2 (1 : Qp).half c ∗
    ⌜c = true → ∃ md, w = .made md [] 0⌝)

/-- **The store's invariant**: its body, or after a crash the crash token `γt` (`PreW`). -/
def storeInv (a : WalA GF) (γw : GName) : IProp GF :=
  inv walStoreUN iprop(storeBody a γw ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) (auxOf γw).1)

instance storeInv_persistent (a : WalA GF) (γw : GName) : Persistent (storeInv a γw) := by
  unfold storeInv; infer_instance

/-- **The store at a phase** (exclusive: the area's per-call rows and the seen bit's other half). -/
def walStoreAt (dir : GoString) (γw : GName) (b : Bool) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗ storeInv a γw ∗ walAreaInv a ∗
    walAreaFreshAK a dir ∗ ghostVar (auxOf γw).2.1 (1 : Qp).half b)

/-- **`isWalStoreU`** (`WalUI`): the store before `Exist`'s `true`, with the handed bit's other half (clear: `Create`
sets it). -/
def isWalStoreU (dir : GoString) (γw : GName) : IProp GF :=
  iprop(walStoreAt dir γw false ∗ ghostVar (auxOf γw).2.2 (1 : Qp).half false)

/-- **`walSeenU`** (`WalUI`; the linear-seen shape of the fix of 2026-12-11): the store after `Exist`'s `true` (a WAL is
there, `bootstrap.go:75-89`). -/
def walSeenU (dir : GoString) (γw : GName) : IProp GF :=
  iprop(walStoreAt dir γw true ∗ ghostVar (auxOf γw).2.2 (1 : Qp).half false)

/-- **`walInvU`** (`WalUI`): the store's persistent part, what the keep holds for a crash. -/
def walInvU (dir : GoString) (γw : GName) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ (letI := a.ext; Fs.FsNoErr)⌝ ∗ storeInv a γw ∗ walAreaInv a)

instance walInvU_persistent (dir : GoString) (γw : GName) : Persistent (walInvU (GF := GF) dir γw) := by
  unfold walInvU; infer_instance

/-- **`walHandedU`** (`WalUI`; design §3's mark): the handed bit's half, set (`Create`'s commit). -/
def walHandedU (γw : GName) : IProp GF := ghostVar (GF := GF) (auxOf γw).2.2 (1 : Qp).half true

instance walHandedU_timeless (γw : GName) : Timeless (walHandedU (GF := GF) γw) := by
  unfold walHandedU; infer_instance

/-- **`walHandleU`** (`WalUI`): the open WAL `h` `Create` returns (`wal.go:283`), its volatile parts (the open handle's
share, the purge right) and the area's per-call rows it gave back. -/
def walHandleU (dir : GoString) (γw : GName) (w : Loc) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.w = w ∧ h.dir = dir⌝ ∗ storage.walOpen h 1 ∗ walPurgeRight h ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
     iprop(Fs.osPathS h.R h.r (DFrac.own 1) h.jr ∗ WalFs.walAreaRes h.jr ∗
       Fs.osCallPerm (Fs.callKey h.R h.r) (1 : Qp).half)))

/-- **`PreW`** (C13; I-W, I-F): the store's crash token `γt`, exclusive and timeless; the handover cell keeps it
until the handover, the crash spends it closing the store's invariant. -/
def preW (γw : GName) : IProp GF := token (GF := GF) (auxOf γw).1

instance preW_timeless (γw : GName) : Timeless (preW (GF := GF) γw) := by
  unfold preW; infer_instance

theorem preW_excl (γw : GName) : preW (GF := GF) γw ∗ preW γw ⊢ False := by
  unfold preW
  iintro ⟨H1, H2⟩
  iapply token_exclusive $$ H1 H2

end reps

/-! ## The realization's families -/

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

include sem wal_sem in
/-- **`ImgR.FW`** for the member whose WAL directory is `dir` (C1). The client mask: everything but the store's
invariant and the WAL's own masks' complement (`WalFs.walAuMask` without `walStoreUN`). The handle is at the
generation's names in the deployment's Go context (`atCtx L`, where the code runs: its `storage.walOpen` is
`go.Semantics`'s). -/
def FW (dir : GoString) (L : GooseLocalGS GF) : WalUI GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  { isWalStoreU := isWalStoreU dir
    walInvU := walInvU dir
    walSeenU := walSeenU dir
    walHandleU := fun γw w =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      walHandleU dir γw w
    walHandedU := walHandedU
    M := WalFs.walAuMask \ ↑walStoreUN }

/-- **`ImgR.RestW`** (C1). -/
def RestW (dir : GoString) (L : GooseLocalGS GF) (w : WalAbs) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  walRestW dir w

/-- **`ImgR.PreW`** (C13). -/
def PreW (L : GooseLocalGS GF) (γw : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  preW γw

include sem wal_sem in
/-- **`ImgR.WH`** (F4, `FreshSpecs.whEq` by `rfl`). -/
def WH (dir : GoString) (L : GooseLocalGS GF) (γw : GName) : IProp GF := (FW dir L).walHandedU γw

include sem wal_sem in
theorem whEq (dir : GoString) (L : GooseLocalGS GF) (γw : GName) : (FW dir L).walHandedU γw = WH dir L γw := rfl

/-- C13: `PreW` is timeless. -/
theorem PreW_timeless (L : GooseLocalGS GF) (γw : GName) : Timeless (PreW L γw) := by
  unfold PreW; infer_instance

end fam

/-! ## The allocation (C7, the WAL part of `FreshSpecs.alloc`) -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The store's allocation from the WAL at rest** (C7; I-W, I-F; design §3): the auxiliary names, then `γw` among
the names encoding them (`ghostVar_alloc_strong`), the store's invariant over the rest representation (seen and handed
bits clear), and the client's half, the store, its persistent part and its pre-handover token. -/
theorem walU_alloc (dir : GoString) (w : WalAbs) (E : CoPset) :
    ⊢ walRestW (GF := GF) dir w ={E}=∗
      ∃ γw : GName, walAbsU (GF := GF) γw (1 : Qp).half w ∗ isWalStoreU dir γw ∗ walInvU dir γw ∗ preW γw := by
  letI : Pos.Countable WalAbs := Perennial.EtcdGrove.Skel.Model.walAbs_countable
  iintro Hr
  iunfold walRestW at Hr
  icases Hr with ⟨%a, Har, Hrep⟩
  iunfold walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γs, Hs⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γc, Hc⟩
  imod (ghostVar_alloc_strong (GF := GF) w (encodes (γt, γs, γc)) (encodes_infinite (γt, γs, γc))) with ⟨%γw, %hγ, Hw⟩
  have hx := auxOf_of_encodes hγ
  icases (ghostVar_split_half (GF := GF) γs 1 false).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases (ghostVar_split_half (GF := GF) γc 1 false).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases (ghostVar_split_half (GF := GF) γw 1 w).1 $$ Hw with ⟨Hw1, Hw2⟩
  ihave Hrun := walRunRep_of_rest a w $$ Hrep
  ihave Hinvu : |={E}=> storeInv a γw $$ [Hw1 Hrun Hct Hs1 Hc1]
  · iunfold storeInv
    iapply inv_alloc
    inext
    ileft
    iunfold storeBody
    iexists w, false, false
    rw [hx]
    iframe Hrun Hct Hs1 Hc1
    isplitl [Hw1]
    · iunfold walAbsU; iexact Hw1
    ipureintro; intro h; cases h
  imod Hinvu with #Hinv
  imodintro
  iexists γw
  isplitl [Hw2]
  · iunfold walAbsU; iexact Hw2
  isplitl [Hak Hs2 Hc2]
  · iunfold isWalStoreU
    rw [hx]
    iframe Hc2
    iunfold walStoreAt
    iexists a
    rw [hx]
    iframe Hinv Hai Hak Hs2
    ipureintro; exact hp
  isplitr
  · iunfold walInvU
    iexists a
    iframe Hinv Hai
    ipureintro; exact hp
  · iunfold preW; rw [hx]; iexact Ht

end alloc

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
