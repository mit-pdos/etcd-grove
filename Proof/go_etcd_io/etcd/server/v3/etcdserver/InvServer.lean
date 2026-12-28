/-
The etcd server's state as the apply thread sees it (`server/v3/etcdserver/server.go`): the
shared vocabulary of `Spec/EtcdServer__*.lean`. Lean-first (no Rocq counterpart); the
protocol is `InvApply.lean`.

- `isServerCI s γ ci` (persistent): `s.consistIndex` is the `*consistentIndex` `ci`, with the
  protocol's invariant.
- `applyBackend γ ci b`: the apply thread's half of `ci.be` (the backend `b`) and the
  backend's read contract for the protocol's boot-window view (`bootView`).
- `hookSpec γ ci TM f` (persistent): `f` is the backend's post-lock hook
  (`getTxPostLockInsideApplyHook`): called under the batch lock (`batchLockInv γ TM`), during
  the application of the entry `i = p + 1` (whose index is the applying index), it sets the
  consistent index to `i` and leaves the entry's writes in flight; it gives back the lock's
  resources but its token (`hookDone`), which `writes_done` returns.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetRaftTerm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.etcdserver

section addrs
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The address of `s.consistIndex`. -/
abbrev srvCIAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"consistIndex" s

end addrs

section typeRepr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

instance (priority := high) etcdServer_typeRepr_u : TypeRepr EtcdServer.underlying EtcdServer :=
  go.type_repr_underlying (u := EtcdServer.underlying)
instance (priority := high) serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
instance (priority := high) serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
instance (priority := high) etcdProgress_typeRepr : TypeRepr etcdProgress.ty etcdProgress :=
  go.type_repr_underlying (u := etcdProgress.underlying)
instance (priority := high) etcdProgress_typeRepr_u : TypeRepr etcdProgress.underlying etcdProgress :=
  go.type_repr_underlying (u := etcdProgress.underlying)
instance (priority := high) toApply_typeRepr : TypeRepr toApply.ty toApply :=
  go.type_repr_underlying (u := toApply.underlying)
instance (priority := high) toApply_typeRepr_u : TypeRepr toApply.underlying toApply :=
  go.type_repr_underlying (u := toApply.underlying)

end typeRepr

/-- The interface value of a `*consistentIndex`. -/
abbrev ciIface [GooseExts] [GoGlobalContext] (ci : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `s.consistIndex` is the consistent index `ci`, with the protocol's invariant
(persistent). (bootstrap restart S4-A, 2026-12-02) The index keeps the pair predicate `srvCIP cl γ.reg
γ.dn` (until then `srvCITriple0 cl`), and the server's boot has ended (`bootEnded`: what
`applySnapshot`'s swap, `ci_swap_auR`, takes). (d6 step a1, 2026-12-08) The protocol invariant at the caller's
link `Lk` (`consInv γ Rw Lk`; every user at the default `TLink.triv` until step a5 passes the server's `srvLink`). -/
def isServerCI (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    -- (2026-12-14, #92 7694885888; ledger) the index's pair predicate at the names' `reg`/`dn` (default `srvCIP cl`;
    -- saved restart: `fun _ _ => ciSaved g cl γ`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl) : IProp GF :=
  iprop(srvCIAddr s ↦□ ciIface ci ∗ isCI ci γ.ci (CIP γ.reg γ.dn) ∗ inv applyN (consInv γ Rw Lk) ∗
    bootEnded γ)

instance isServerCI_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (Rw : TRow GF)
    (Lk : TLink GF) (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl) :
    Persistent (isServerCI (GF := GF) s γ ci cl Rw Lk CIP) := by
  unfold isServerCI; infer_instance

/- (T10 session 10) The lemmas below are generic over the protocol's image row `Rw` (`consInv γ Rw`,
`InvApply.lean`); a caller at the trivial row passes nothing. -/
variable {Rw : TRow GF}

section metaRd
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A reader slot of the backend `bl`** at the names `γB`, `P` (2026-11-29, the meta-read fix): a
slot of its read transaction's lock and a share of its open token, what the real `readTx.RLock`
takes (`mvcc.bkRTx γB P bl`, mvcc's reader token, is this by definition). -/
def metaSlot (γB : backend.BNames) (P : backend.BParams) (bl : Loc) : IProp GF :=
  iprop(backend.rdTok γB P bl ∗ backend.bOpen γB backend.rdOpen)

/-- (I-R; D67 layers 4b+3c, ledger 11ae0cb3d21) **The batch lock holder's lent read, at the names' mode**: at
`γ.rd = true` its read of the backend `bl`'s shared read transaction (`backend.rtHeldBL`, 3c's read, lent to the
post-lock hook), at `γ.rd = false` nothing. -/
def rdHeld (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl rtx : Loc) (nm : backend.DBNames)
    (rv : backend.RView) : IProp GF :=
  if γ.rd then backend.rtHeldBLN γB P bl rtx nm rv else iprop(emp)

theorem rdHeld_false (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl rtx : Loc)
    (nm : backend.DBNames) (rv : backend.RView) (h : γ.rd = false) : rdHeld (GF := GF) γ γB P bl rtx nm rv = iprop(emp) := by
  unfold rdHeld; rw [h]; rfl

theorem rdHeld_true (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl rtx : Loc)
    (nm : backend.DBNames) (rv : backend.RView) (h : γ.rd = true) :
    rdHeld (GF := GF) γ γB P bl rtx nm rv = backend.rtHeldBLN γB P bl rtx nm rv := by
  unfold rdHeld; rw [h]; rfl

/-- `rdHeld` at two locations equal in the mode that reads. -/
theorem rdHeld_congr (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl1 bl2 rtx : Loc)
    (nm : backend.DBNames) (rv : backend.RView) (h : γ.rd = true → bl1 = bl2) :
    rdHeld (GF := GF) γ γB P bl1 rtx nm rv = rdHeld γ γB P bl2 rtx nm rv := by
  cases hr : γ.rd
  · rw [rdHeld_false _ _ _ _ _ _ _ hr, rdHeld_false _ _ _ _ _ _ _ hr]
  · rw [h hr]

/-- **What a run of the post-lock hook is lent** (2026-12-27): the batch lock holder's read at the names' mode
(`rdHeld`), or (`nz`) nothing, for a run at a non-zero consistent index, whose `UnsafeConsistentIndex` reads no
backend (`hookRdOk`). -/
def hookRd (γ : ApplyNames) (nz : Bool) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) : IProp GF :=
  if nz then iprop(emp) else rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv

theorem hookRd_true (γ : ApplyNames) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) :
    hookRd (GF := GF) γ true bl rtx nm rv = iprop(emp) := rfl

theorem hookRd_false (γ : ApplyNames) (bl rtx : Loc) (nm : backend.DBNames) (rv : backend.RView) :
    hookRd (GF := GF) γ false bl rtx nm rv = rdHeld γ γ.ph.bn γ.ph.bP bl rtx nm rv := rfl

/-- When `hookRd γ nz` is enough for the hook at the state `st` and the backend `b`: with no read lent the index is
not 0; with the read lent, it is `b`'s. -/
abbrev hookRdOk (γ : ApplyNames) (st : ApplyState) (b : GoInterface) (bl : Loc) (nz : Bool) : Prop :=
  (nz = true → st.k ≠ W64 0) ∧
    (nz = false → γ.rd = true → b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl)

/-- (I-R; D67 layers 4b+3c, ledger 11ae0cb3d21) **The resource of the meta reads without `RLock`** (the post-lock
hook's `UnsafeConsistentIndex`), at the names' mode: the batch lock's token `γ.pend`, a reader slot, and the batch
lock holder's lent read (`rdHeld`: at `γ.rd = true`, 3c's `rtHeldBL`). At `γ.rd = false` it is the earlier
`token γ.pend ∗ metaSlot γB P bl`. -/
def metaBL (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl rtx : Loc) (nm : backend.DBNames)
    (rv : backend.RView) : IProp GF :=
  iprop(token γ.pend ∗ metaSlot γB P bl ∗ rdHeld γ γB P bl rtx nm rv)

/-- **The apply thread's meta reads of the backend `bl`, at its names** (2026-11-29, the meta-read
fix): `b` is `bl`, the apply thread owns one of its reader slots (`metaSlot γB P bl`), and its
`ReadTx` reads the meta keys at the boot-window view `bootView γ` (`isMetaBackend`; 2026-12-02:
until then `readView γ`) with that slot as the reader's token `RT` (its `RLock` takes it, its
`RUnlock` gives it back) and, for the reads without `RLock` (`UnsafeConsistentIndex`'s, which the
post-lock hook makes), the batch lock's token `γ.pend` with that slot. The slot holds a share of
the open token, so no read is possible once a `Close` has taken the whole token: the slot must be
given back to it. Its persistent part is `bootMetaAt` (`applyMetaAt_of_boot`). -/
def applyMetaAt (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    metaSlot γB P bl ∗
    -- (I-R; D67 lead 8) the unlocked reads at the names' mode (`metaBL`), for any lent read
    □ ∀ (rtx : Loc) (nm : backend.DBNames) (rv : backend.RView),
      isMetaBackend b (⊤ \ ↑applyN) (bootView γ) (metaSlot γB P bl) (metaBL γ γB P bl rtx nm rv))

/-- **The boot window's meta reads of the backend `bl`, at its names** (persistent; 2026-12-02):
`applyMetaAt` without the reader's slot: `b` is `bl`, whose `ReadTx` reads the meta keys at the
boot view `bootView γ` (`isMetaBackend`) for one of its reader slots (`metaSlot γB P bl`: `RLock`
takes it, `RUnlock` gives it back) and, for the reads without `RLock`, the batch lock's token
`γ.pend` with a slot. What `bootstrapBackend.metaSnap.law` concludes of a backend opened at the
protocol's names; `BootMetaView.lean`'s `bootMetaAt_gate` reads it at the pure view of `γ.m0`. -/
def bootMetaAt (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    -- (I-R; D67 lead 8) the unlocked reads at the names' mode (`metaBL`), for any lent read
    □ ∀ (rtx : Loc) (nm : backend.DBNames) (rv : backend.RView),
      isMetaBackend b (⊤ \ ↑applyN) (bootView γ) (metaSlot γB P bl) (metaBL γ γB P bl rtx nm rv))

instance bootMetaAt_persistent (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) : Persistent (bootMetaAt (GF := GF) γ γB P bl b) := by
  unfold bootMetaAt; infer_instance

/-- `bootMetaAt` with a reader's slot is `applyMetaAt`. -/
theorem applyMetaAt_of_boot (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams)
    (bl : Loc) (b : GoInterface) :
    metaSlot (GF := GF) γB P bl ∗ bootMetaAt γ γB P bl b ⊢ applyMetaAt γ γB P bl b := by
  iintro ⟨Hsl, Hm⟩
  iunfold bootMetaAt at Hm
  icases Hm with ⟨%Hb, #Hmb⟩
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hsl Hmb

/-- **The apply thread's meta reads of the backend `b`** (2026-11-29, the meta-read fix):
`applyMetaAt` at some names whose open token's names are the protocol's physical ones
(`γ.ph.bopn`, `γ.ph.bcls`), so that the backend's `Close` can take the slot's open share back
(`applyMeta_share`). Until then `isMetaBackend b (⊤ \ ↑applyN) readView`, persistent, with no
token for its reads, `RLock` or `RUnlock`. -/
def applyMeta (γ : ApplyNames) (b : GoInterface) : IProp GF :=
  iprop(∃ (γB : backend.BNames) (P : backend.BParams) (bl : Loc),
    ⌜γB.opn = γ.ph.bopn ∧ γB.cls = γ.ph.bcls ∧
      -- (I-L; D67 layer 4, ledger 472857eec67) the names and parameters pinned to the physical names' backend
      γB = γ.ph.bn ∧ P = γ.ph.bP⌝ ∗ applyMetaAt γ γB P bl b)

/-- The open token depends only on its two names. -/
theorem bOpen_congr (γ1 γ2 : backend.BNames) (q : Qp) (h1 : γ1.opn = γ2.opn)
    (h2 : γ1.cls = γ2.cls) : backend.bOpen (GF := GF) γ1 q = backend.bOpen γ2 q := by
  unfold backend.bOpen; rw [h1, h2]

/-- **The meta reader's open share, for a `Close`** of the backend at the names `γB'` (those of
the protocol's physical names). -/
theorem applyMeta_share (γ : ApplyNames) (b : GoInterface) (γB' : backend.BNames)
    (h1 : γ.ph.bopn = γB'.opn) (h2 : γ.ph.bcls = γB'.cls) :
    applyMeta (GF := GF) γ b ⊢ backend.bOpen γB' backend.rdOpen := by
  iintro Hm
  iunfold applyMeta at Hm
  icases Hm with ⟨%γB, %P, %bl, %Hn, Hat⟩
  iunfold applyMetaAt at Hat
  icases Hat with ⟨-, Hslot, -⟩
  iunfold metaSlot at Hslot
  icases Hslot with ⟨-, Ho⟩
  rw [bOpen_congr γB γB' backend.rdOpen (Hn.1.trans h1) (Hn.2.1.trans h2)] at *
  iexact Ho

/-- `applyMetaAt` is an `applyMeta` at names agreeing with the protocol's. -/
theorem applyMeta_of_at (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) (h1 : γB.opn = γ.ph.bopn) (h2 : γB.cls = γ.ph.bcls) (h3 : γB = γ.ph.bn)
    (h4 : P = γ.ph.bP) :
    applyMetaAt (GF := GF) γ γB P bl b ⊢ applyMeta γ b := by
  iintro Hat
  iunfold applyMeta
  iexists γB, P, bl
  iframe Hat
  ipureintro; exact ⟨h1, h2, h3, h4⟩

/-- The apply thread's backend: its half of `ci.be`, the backend `b`, whose read view is the
protocol's, with its reader's slot (`applyMeta`; 2026-11-29, the meta-read fix: until then
`isMetaBackend` at the then read view, no token). -/
def applyBackend (γ : ApplyNames) (ci : Loc) (b : GoInterface) : IProp GF :=
  iprop(ciOwner ci b ∗ applyMeta γ b)

/-- The batch lock's resources but its token: what the post-lock hook leaves, the entry's
writes in flight. -/
def hookDone (γ : ApplyNames) (TM : MetaCI → IProp GF) : IProp GF :=
  iprop(∃ mm : MetaCI, ghostVar γ.mt (1 : Qp).half mm.1 ∗ TM mm ∗ applyRegdF γ ∗
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ))

/-- The protocol's state after reading `ci` (`ConsistentIndex`/`UnsafeConsistentIndex`):
loaded if it was 0. -/
def stLoaded (γ : ApplyNames) (st : ApplyState) : ApplyState :=
  if st.k = W64 0 then { st with k := γ.m0.1 } else st

/-- Loading keeps the effective consistent index (restart3 A1: the merge's window guard). -/
theorem stLoaded_ciEff (γ : ApplyNames) (st : ApplyState) : ciEff γ (stLoaded γ st).k = ciEff γ st.k := by
  unfold stLoaded
  by_cases h : st.k = W64 0
  · rw [if_pos h]; simp only [ciEff, h, ite_self, ↓reduceIte]
  · rw [if_neg h]

/-- Loading keeps the next index `p`. -/
theorem stLoaded_p (γ : ApplyNames) (st : ApplyState) : (stLoaded γ st).p = st.p := by
  unfold stLoaded; split <;> rfl

/-- Loading keeps the pending flag. -/
theorem stLoaded_pending (γ : ApplyNames) (st : ApplyState) : (stLoaded γ st).pending = st.pending := by
  unfold stLoaded; split <;> rfl

/-- Loading is idempotent: a loaded state stays as it is (`srvCiC`'s condition). -/
theorem stLoaded_idem (γ : ApplyNames) (st : ApplyState) :
    stLoaded γ (stLoaded γ st) = stLoaded γ st := by
  unfold stLoaded
  by_cases h : st.k = W64 0
  · rw [if_pos h]; split <;> rfl
  · rw [if_neg h, if_neg h]

/-- (keepfix-d, route (i)) A loaded state (`srvCiC`'s condition) at index 0 is one whose backend's
index is 0: the get-supply of `ci_get_au` holds purely. -/
theorem stLoaded_self_k0 (γ : ApplyNames) (st : ApplyState) (h : stLoaded γ st = st) :
    st.k = W64 0 → γ.m0.1 = W64 0 := by
  intro hk
  unfold stLoaded at h
  rw [if_pos hk] at h
  have h' := congrArg ApplyState.k h
  simp only at h'
  rw [h', hk]

/-- (keepfix-d, route (i)) The pure invariant `st.k = 0 → γ.m0.1 = 0` is `stLoaded γ st = st`. -/
theorem stLoaded_self_of_k0 (γ : ApplyNames) (st : ApplyState) (h : st.k = W64 0 → γ.m0.1 = W64 0) :
    stLoaded γ st = st := by
  unfold stLoaded
  by_cases hk : st.k = W64 0
  · rw [if_pos hk, h hk, ← hk]
  · rw [if_neg hk]

/-- Reading `ci` through `ConsistentIndex`/`UnsafeConsistentIndex` (by the apply thread,
outside an entry's flight): the update their specs take. It returns `ciEff γ st.k`, and
loads `ci` if it was 0. -/
theorem ci_get_au (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (rt : w64) (st : ApplyState) (hp : st.pending = false) (Φ : val → IProp GF)
    (Lk : TLink GF := TLink.triv) (M : IProp GF := iprop(True))
    (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    inv applyN (consInv γ Rw Lk) ⊢
      -- (keepfix-d) the pair predicate of the meta keys the backend was opened with, which the load
      -- stores; or (route (i)) no load of a non-zero index: a state at 0 is one whose backend's index is 0
      (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) -∗ applyThread γ st -∗ M -∗
      (applyThread γ (stLoaded γ st) -∗ M -∗ ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗
        if k = W64 0 then
          readCIAU (⊤ \ ↑applyN) (bootView γ) (fun m => iprop((⌜m.1 = W64 0⌝ ∨ □ P m.1 m.2 rt) ∗
            |={⊤ \ ↑ciN, ∅}=> ∃ k' : w64,
            ciIdx γ.ci k' ∗ (ciIdx γ.ci m.1 ={∅, ⊤ \ ↑ciN}=∗ (ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #m.1))))
        else (ciOwner ci b -∗ ciRaftTerm γ.ci rt -∗ Φ #k)) := by
  iintro #Hinv #HP0 Hst HM HΦ
  iapply ci_read_au (Lk := Lk) γ st _ $$ Hinv Hst
  iintro Hst
  by_cases hk : st.k = W64 0
  · -- (keepfix-d, route (i)) the supply at the loaded pair: its index 0, or its predicate
    ihave #HP1 : iprop(⌜γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) $$ []
    · icases HP0 with (%h | #HP0)
      · ileft; ipureintro; exact h hk
      · iright; iexact HP0
    iclear HP0
    simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply read_ci_boot_au (Lk := Lk) γ st ⟨hp, Or.inl hk⟩ $$ Hinv Hst
    iintro Hst
    rw [loadedMeta_fst]
    isplitr
    · unfold loadedMeta
      by_cases h0 : γ.m0.1 = W64 0
      · simp only [h0, ↓reduceIte]; ileft; ipureintro; simp
      · icases HP1 with (%h | #HP1)
        · exact absurd h h0
        · simp only [h0, ↓reduceIte]; iright; imodintro; iexact HP1
    iapply ci_load_store_au (Lk := Lk) (M := M) (hM := hM) γ st hk hp $$ Hinv Hst HM
    iintro Hst HM
    iapply HΦ $$ Hst HM
  · simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply HΦ $$ Hst HM

/-! ## The consistent index's operations in the protocol's terms

Specs derived from the consistent index's specs (taken as hypotheses), with the protocol's
updates (`InvApply.lean`) at their linearization points. They take the continuation without
a later (as Perennial's `sync/atomic` specs do, and unlike a Hoare triple): the consistent
index's specs give it to the caller inside their atomic updates, where no step strips one. -/

section derived
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- `ci.ConsistentIndex()` by the apply thread at its meta reader's names: `ciEff`, loading `ci` if
it was 0 (the load's `RLock` takes the slot, its `RUnlock` gives it back). -/
theorem wp_ci_getAt (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (γB : backend.BNames)
    (Pb : backend.BParams) (bl : Loc) (b : GoInterface) (rt : w64) (st : ApplyState)
    (hp : st.pending = false) (Lk : TLink GF := TLink.triv) (M : IProp GF := iprop(True))
    (hM : lkMoveK γ Lk M := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThread γ st ∗ ciOwner ci b ∗
      applyMetaAt γ γB Pb bl b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗ M) -∗
      (applyThread γ (stLoaded γ st) ∗ ciOwner ci b ∗ applyMetaAt γ γB Pb bl b ∗
        ciRaftTerm γ.ci rt ∗ M -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hat, Hrt, #HP0, HM⟩ HΦ
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  ihave #Hmb0 := Hmb $$ %Loc.null %(default : backend.DBNames) %((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf))
  iapply (hC ci γ.ci P b rt (⊤ \ ↑applyN) (bootView γ) (metaSlot γB Pb bl)
      (metaBL γ γB Pb bl Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)))) $$ [Hown Hrt Hslot] [HΦ Hst HM]
  · iframe Hpkg Hci Hown Hmb0 Hrt Hslot
  iapply ci_get_au (Lk := Lk) (M := M) (hM := hM) P γ ci b rt st hp
    (fun v => iprop(metaSlot γB Pb bl -∗ Φ v)) $$ Hinv HP0 Hst HM
  iintro Hst HM Hown Hrt Hslot
  iapply HΦ
  iframe Hst Hown Hrt HM
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `UnsafeConsistentIndex`'s spec for a caller that holds the backend's read contract and `BL` whatever the index is
(given back in both cases). -/
theorem ci_unsafe_held (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (b : GoInterface) (rt : w64) (E : CoPset)
    (View : MetaCI → IProp GF) (RT BL : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗ isCI ci γ P ∗ ciOwner ci b ∗
      ciRaftTerm γ rt ∗ isMetaBackend b E View RT BL ∗ BL) -∗
    (|={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ k ∗ (ciIdx γ k ={∅, ⊤ \ ↑ciN}=∗
      if k = W64 0 then
        readCIAU E View (fun m => iprop((⌜m.1 = W64 0⌝ ∨ □ P m.1 m.2 rt) ∗
          |={⊤ \ ↑ciN, ∅}=> ∃ k' : w64, ciIdx γ k' ∗
          (ciIdx γ m.1 ={∅, ⊤ \ ↑ciN}=∗ (ciOwner ci b -∗ ciRaftTerm γ rt -∗ BL -∗ Φ #m.1))))
      else (ciOwner ci b -∗ ciRaftTerm γ rt -∗ BL -∗ Φ #k))) -∗
    WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex")) (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hown, Hrt, #Hbe, HBL⟩ HΦ
  iapply (hU ci γ P b rt E View RT BL) $$ [Hown Hrt] [HΦ HBL]
  · iframe Hpkg Hci Hown Hrt
  imod HΦ with ⟨%k, Hk, HΦ⟩
  imodintro
  iexists k
  iframe Hk
  iintro Hk
  imod HΦ $$ Hk with HΦ
  imodintro
  by_cases h : k = W64 0
  · simp only [h, ↓reduceIte]
    iframe Hbe HBL
    iexact HΦ
  · simp only [h, ↓reduceIte]
    iintro Hown Hrt
    iapply HΦ $$ Hown Hrt HBL

/-- `ci.UnsafeConsistentIndex()` by the apply thread, holding the batch lock's token `γ.pend`
(its unlocked reads hold it with the meta reader's slot: `applyMetaAt`): `ciEff`, loading `ci` if
it was 0. -/
theorem wp_ci_unsafeGet (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false)
    -- (D67 lead 8; the scratch's `wp_ci_unsafeGet3c`) the batch lock holder's lent read at the names' mode, of the
    -- backend `b` is at
    (blr rtx : Loc) (nm : backend.DBNames) (rv : backend.RView)
    (hb : γ.rd = true → b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #blr)
    (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThread γ st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt) ∗
      token γ.pend ∗ rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv) -∗
      (applyThread γ (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ token γ.pend ∗
        rdHeld γ γ.ph.bn γ.ph.bP blr rtx nm rv -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #HP0, Htok, Hrd⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %Pb, %bl, %Hn, Hat⟩
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  -- the same names (4a's pins) and, in the mode that reads, the same location (`b`'s)
  obtain ⟨hn1, hn2, hγB, hPb⟩ := Hn
  subst hγB hPb
  have hbl : γ.rd = true → blr = bl := fun hr =>
    go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 ((hb hr).symm.trans Hb)).2
  rw [rdHeld_congr γ γ.ph.bn γ.ph.bP blr bl rtx nm rv hbl] at *
  ihave #HmbR := Hmb $$ %rtx %nm %rv
  iapply (ci_unsafe_held hU ci γ.ci P b rt (⊤ \ ↑applyN) (bootView γ) (metaSlot γ.ph.bn γ.ph.bP bl)
      (metaBL γ γ.ph.bn γ.ph.bP bl rtx nm rv)) $$ [Hown Hrt Htok Hslot Hrd] [HΦ Hst]
  · iframe Hpkg Hci Hown HmbR Hrt
    iunfold metaBL
    iframe Htok Hslot Hrd
  ihave HM : (iprop(True) : IProp GF) $$ []
  · itrivial
  iapply ci_get_au P γ ci b rt st hp
    (fun v => iprop(metaBL γ γ.ph.bn γ.ph.bP bl rtx nm rv -∗ Φ v)) Lk iprop(True) hM $$ Hinv HP0 Hst HM
  iintro Hst - Hown Hrt HBL
  iunfold metaBL at HBL
  icases HBL with ⟨Htok, Hslot, Hrd⟩
  iapply HΦ
  iframe Hst Hrt Htok Hrd
  iunfold applyBackend
  iframe Hown
  iunfold applyMeta
  iexists γ.ph.bn, γ.ph.bP, bl
  isplitr
  · ipureintro; exact ⟨hn1, hn2, rfl, rfl⟩
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `ci.ConsistentIndex()` by the apply thread: `ciEff`, loading `ci` if it was 0. (d6 §13.12) At a
link `Lk` that moves with `k` alone (`lkMoveK … True`: the server's, `lkMoveK_srvLink`; the trivial one by
default). -/
theorem wp_ci_get (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (rt : w64)
    (st : ApplyState) (hp : st.pending = false) (Lk : TLink GF := TLink.triv)
    (hM : lkMoveK γ Lk iprop(True) := by exact lkMoveK_triv _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThread γ st ∗ applyBackend γ ci b ∗
      ciRaftTerm γ.ci rt ∗ (⌜st.k = W64 0 → γ.m0.1 = W64 0⌝ ∨ □ P γ.m0.1 γ.m0.2 rt)) -∗
      (applyThread γ (stLoaded γ st) ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Hrt, #HP0⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %Pb, %bl, %Hn, Hat⟩
  iapply (wp_ci_getAt hC P γ ci γB Pb bl b rt st hp Lk iprop(True) hM) $$ [Hst Hown Hat Hrt] [HΦ]
  · iframe Hpkg Hci Hinv Hst Hown Hat Hrt HP0
    try itrivial
  iintro ⟨Hst, Hown, Hat, Hrt, -⟩
  iapply HΦ
  iframe Hst Hrt
  iunfold applyBackend
  iframe Hown
  iunfold applyMeta
  iexists γB, Pb, bl
  iframe Hat
  ipureintro; exact Hn

/-- The post-lock hook's `ci.SetConsistentIndex(i, t)`, holding the batch lock's token, for
the entry `i = p + 1`: its writes are now in flight. -/
theorem wp_ci_hookSet (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i)
    (Lk : TLink GF) (R : IProp GF)
    (hL : R ∗ consLk γ Lk st ⊢ |==> (R ∗ consLk γ Lk { st with k := i, pending := true })) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThread γ st ∗ token γ.pend ∗
      ciRaftTerm γ.ci rt ∗ (⌜i = W64 0⌝ ∨ □ P i t rt) ∗ R) -∗
      (applyThread γ { st with k := i, pending := true } -∗ ciRaftTerm γ.ci rt -∗ R -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Htok, Hrt, #HP, HR⟩ HΦ
  iapply (hS ci γ.ci P i t rt) $$ [Hrt] [HΦ Hst Htok HR]
  · iframe Hpkg Hci Hrt HP
  iapply hook_set_auR γ st i _ hp hi hlt Lk R hL $$ Hinv Hst Htok HR
  iintro Hst HR Hrt
  iapply HΦ $$ Hst Hrt HR

/-- The deferred `ci.SetConsistentIndex(i, t)` of `applyEntryNormal`, outside the batch lock,
for a processed entry `i` above `ci`. -/
theorem wp_ci_advance (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (P : w64 → w64 → w64 → IProp GF) (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t rt : w64)
    (hp : st.pending = false) (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i)
    (Lk : TLink GF := TLink.triv)
    (hL : lkStep γ Lk iprop(True) st { st with k := i } := by exact lkStep_triv _ _ _ _) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci P ∗ inv applyN (consInv γ Rw Lk) ∗ applyThread γ st ∗ ciRaftTerm γ.ci rt ∗
      (⌜i = W64 0⌝ ∨ □ P i t rt)) -∗
      (applyThread γ { st with k := i } -∗ ciRaftTerm γ.ci rt -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hrt, #HP⟩ HΦ
  iapply (hS ci γ.ci P i t rt) $$ [Hrt] [HΦ Hst]
  · iframe Hpkg Hci Hrt HP
  iapply ci_advance_au γ st i hp hle hlt _ Lk hL $$ Hinv Hst
  iintro Hst
  iapply HΦ $$ Hst

/-- (keepfix (c) step 1) The raised raft term is not 0 when either side is not. -/
theorem rtMax_ne0 {rt r : w64} (h : rt ≠ W64 0 ∨ r ≠ W64 0) : rtMax rt r ≠ W64 0 := by
  unfold rtMax
  split <;> rename_i hl <;> intro h0 <;> subst h0 <;> rcases h with h | h <;>
    first | exact h rfl | (apply h; word) | (exfalso; word)

/-- (keepfix (c) step 1) `applyAll`'s `s.consistIndex.SetRaftTerm(r)` (`server.go:991-993`), at the server's
triple predicate: the mirror goes to `rtMax rt r`; the predicate survives, since its raft term only has to be
non-zero (S4-A: or the index is a boot index, `srvCIP`, whatever the raft term). -/
theorem wp_ci_setRaftTerm (hR : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γ : ApplyNames) (ci : Loc) (rt r : w64) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci (srvCIP cl γ.reg γ.dn) ∗ ciRaftTerm γ.ci rt) -∗
      ▷ (ciRaftTerm γ.ci (rtMax rt r) -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm"))
        (Val #r)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, Hrt⟩ HΦ
  iapply (hR ci γ.ci (srvCIP cl γ.reg γ.dn) rt r) $$ [Hrt] HΦ
  iframe Hpkg Hci Hrt
  imodintro
  iintro %k %t #Hp
  iunfold srvCIP at Hp
  icases Hp with ⟨#Hp, (%Hne | #Hbi)⟩
  · iunfold srvCIP
    iframe Hp
    ileft; ipureintro; exact rtMax_ne0 (Or.inl Hne)
  iunfold srvCIP
  iframe Hp
  iright; iexact Hbi

end derived

end metaRd

end defs

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The post-lock hook's contract (persistent). (keepfix (c), 2026-11-28, row A of `keepfix-c-AB.md` /
`keepfix-c-design.md` rev 2, approved) Of the cluster `cl`: the caller also holds the raft term's mirror (given
back), a loaded state, and the triple predicate of the applying pair at the current raft term. (I-R; D67 layer 4b,
lead 8, ledger 11ae0cb3d21) At the names' mode: at `γ.rd = true` the caller lends the hook its read of the backend
`bl` that `b` is (`rdHeld`: `backend.rtHeldBL γ.ph.bn γ.ph.bP bl rtx rv`), which the hook's unlocked read uses
(`metaBL`) and gives back; at `γ.rd = false` nothing is lent (`emp`). (2026-12-27) Or, at `nz`, a non-zero index in
place of the lent read (`hookRd`, `hookRdOk`): the hook then reads no backend. -/
def hookSpec (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName) (f : val) : IProp GF :=
  iprop(∀ (q : Qp) (st : ApplyState) (i t rt : w64) (b : GoInterface) (bl rtx : Loc) (nm : backend.DBNames)
      (rv : backend.RView) (nz : Bool),
    {{ batchLockInv γ TM ∗ applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
        lendRead γw false ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i ∧
          -- (keepfix) the state loaded: the hook's `UnsafeConsistentIndex` loads only a 0 index
          stLoaded γ st = st⌝ ∗
        -- (keepfix) the predicate of the triple the hook stores: the applying pair at the current raft term
        -- (step 1: certificate-free, `srvCITriple0`; step 2: `srvCITriple`)
        □ srvCITriple0 cl i t rt ∗
        ⌜hookRdOk γ st b bl nz⌝ ∗ hookRd γ nz bl rtx nm rv }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        hookRd γ nz bl rtx nm rv }})

instance hookSpec_persistent (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (γw : GName)
    (f : val) : Persistent (hookSpec (GF := GF) γ ci cl TM γw f) := by
  unfold hookSpec; infer_instance

end hook

end EtcdGrove
end Perennial
