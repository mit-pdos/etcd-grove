/-
The etcd server's state as the apply thread sees it (`server/v3/etcdserver/server.go`): the
shared vocabulary of `Spec/EtcdServer__*.lean`. Lean-first (no Rocq counterpart); the
protocol is `InvApply.lean`.

- `isServerCI s γ ci` (persistent): `s.consistIndex` is the `*consistentIndex` `ci`, with the
  protocol's invariant.
- `applyBackend γ ci b`: the apply thread's half of `ci.be` (the backend `b`) and the
  backend's read contract for the protocol's read view (`readView`).
- `hookSpec γ ci TM f` (persistent): `f` is the backend's post-lock hook
  (`getTxPostLockInsideApplyHook`): called under the batch lock (`batchLockInv γ TM`), during
  the application of the entry `i = p + 1` (whose index is the applying index), it sets the
  consistent index to `i` and leaves the entry's writes in flight; it gives back the lock's
  resources but its token (`hookDone`), which `writes_done` returns.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex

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
(persistent). -/
def isServerCI (s : Loc) (γ : ApplyNames) (ci : Loc) : IProp GF :=
  iprop(srvCIAddr s ↦□ ciIface ci ∗ isCI ci γ.ci ∗ inv applyN (consInv γ))

instance isServerCI_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) :
    Persistent (isServerCI (GF := GF) s γ ci) := by
  unfold isServerCI; infer_instance

section metaRd
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A reader slot of the backend `bl`** at the names `γB`, `P` (2026-11-29, the meta-read fix): a
slot of its read transaction's lock and a share of its open token, what the real `readTx.RLock`
takes (`mvcc.bkRTx γB P bl`, mvcc's reader token, is this by definition). -/
def metaSlot (γB : backend.BNames) (P : backend.BParams) (bl : Loc) : IProp GF :=
  iprop(backend.rdTok γB P bl ∗ backend.bOpen γB backend.rdOpen)

/-- **The apply thread's meta reads of the backend `bl`, at its names** (2026-11-29, the meta-read
fix): `b` is `bl`, the apply thread owns one of its reader slots (`metaSlot γB P bl`), and its
`ReadTx` reads the meta keys at the read view `readView γ` (`isMetaBackend`) with that slot as the
reader's token `RT` (its `RLock` takes it, its `RUnlock` gives it back) and, for the reads without
`RLock` (`UnsafeConsistentIndex`'s, which the post-lock hook makes), the batch lock's token
`γ.pend` with that slot. The slot holds a share of the open token, so no read is possible once a
`Close` has taken the whole token: the slot must be given back to it. -/
def applyMetaAt (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) : IProp GF :=
  iprop(⌜b = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bl⌝ ∗
    metaSlot γB P bl ∗
    isMetaBackend b (⊤ \ ↑applyN) (readView γ) (metaSlot γB P bl)
      iprop(token γ.pend ∗ metaSlot γB P bl))

/-- **The apply thread's meta reads of the backend `b`** (2026-11-29, the meta-read fix):
`applyMetaAt` at some names whose open token's names are the protocol's physical ones
(`γ.ph.bopn`, `γ.ph.bcls`), so that the backend's `Close` can take the slot's open share back
(`applyMeta_share`). Until then `isMetaBackend b (⊤ \ ↑applyN) (readView γ)`, persistent, with no
token for its reads, `RLock` or `RUnlock`. -/
def applyMeta (γ : ApplyNames) (b : GoInterface) : IProp GF :=
  iprop(∃ (γB : backend.BNames) (P : backend.BParams) (bl : Loc),
    ⌜γB.opn = γ.ph.bopn ∧ γB.cls = γ.ph.bcls⌝ ∗ applyMetaAt γ γB P bl b)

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
  rw [bOpen_congr γB γB' backend.rdOpen (Hn.1.trans h1) (Hn.2.trans h2)] at *
  iexact Ho

/-- `applyMetaAt` is an `applyMeta` at names agreeing with the protocol's. -/
theorem applyMeta_of_at (γ : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) (h1 : γB.opn = γ.ph.bopn) (h2 : γB.cls = γ.ph.bcls) :
    applyMetaAt (GF := GF) γ γB P bl b ⊢ applyMeta γ b := by
  iintro Hat
  iunfold applyMeta
  iexists γB, P, bl
  iframe Hat
  ipureintro; exact ⟨h1, h2⟩

/-- The apply thread's backend: its half of `ci.be`, the backend `b`, whose read view is the
protocol's, with its reader's slot (`applyMeta`; 2026-11-29, the meta-read fix: until then
`isMetaBackend b (⊤ \ ↑applyN) (readView γ)`, no token). -/
def applyBackend (γ : ApplyNames) (ci : Loc) (b : GoInterface) : IProp GF :=
  iprop(ciOwner ci b ∗ applyMeta γ b)

/-- The batch lock's resources but its token: what the post-lock hook leaves, the entry's
writes in flight. -/
def hookDone (γ : ApplyNames) (TM : MetaCI → IProp GF) : IProp GF :=
  iprop(∃ mm : MetaCI, ghostVar γ.mt (1 : Qp).half mm.1 ∗ TM mm ∗ applyRegdF γ ∗
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ))

/-- The post-lock hook's contract (persistent). -/
def hookSpec (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (f : val) : IProp GF :=
  iprop(∀ (st : ApplyState) (i t : w64) (b : GoInterface),
    {{ batchLockInv γ TM ∗ applyThread γ st ∗ ciApplying ci i t ∗ applyBackend γ ci b ∗
        ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
          uint.Z (ciEff γ st.k) < uint.Z i⌝ }}
      (App (Val f) (Val #()))
    {{ RET #(); hookDone γ TM ∗ applyThread γ { st with k := i, pending := true } ∗
        ciApplying ci i t ∗ applyBackend γ ci b }})

instance hookSpec_persistent (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (f : val) :
    Persistent (hookSpec (GF := GF) γ ci TM f) := by
  unfold hookSpec; infer_instance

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

/-- Reading `ci` through `ConsistentIndex`/`UnsafeConsistentIndex` (by the apply thread,
outside an entry's flight): the update their specs take. It returns `ciEff γ st.k`, and
loads `ci` if it was 0. -/
theorem ci_get_au (γ : ApplyNames) (ci : Loc) (b : GoInterface) (st : ApplyState)
    (hp : st.pending = false) (Φ : val → IProp GF) :
    inv applyN (consInv γ) ⊢ applyThread γ st -∗
      (applyThread γ (stLoaded γ st) -∗ ciOwner ci b -∗ Φ #(ciEff γ st.k)) -∗
      |={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ.ci k ∗ (ciIdx γ.ci k ={∅, ⊤ \ ↑ciN}=∗
        if k = W64 0 then
          readCIAU (⊤ \ ↑applyN) (readView γ) (fun m => iprop(|={⊤ \ ↑ciN, ∅}=> ∃ k' : w64,
            ciIdx γ.ci k' ∗ (ciIdx γ.ci m.1 ={∅, ⊤ \ ↑ciN}=∗ (ciOwner ci b -∗ Φ #m.1))))
        else (ciOwner ci b -∗ Φ #k)) := by
  iintro #Hinv Hst HΦ
  iapply ci_read_au γ st _ $$ Hinv Hst
  iintro Hst
  by_cases hk : st.k = W64 0
  · simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply read_ci_au γ st hk $$ Hinv Hst
    iintro Hst
    rw [loadedMeta_fst]
    iapply ci_load_store_au γ st hk hp $$ Hinv Hst
    iintro Hst
    iapply HΦ $$ Hst
  · simp only [stLoaded, ciEff, hk, ↓reduceIte]
    iapply HΦ $$ Hst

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
    (γ : ApplyNames) (ci : Loc) (γB : backend.BNames) (P : backend.BParams) (bl : Loc)
    (b : GoInterface) (st : ApplyState) (hp : st.pending = false) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci ∗ inv applyN (consInv γ) ∗ applyThread γ st ∗ ciOwner ci b ∗
      applyMetaAt γ γB P bl b) -∗
      (applyThread γ (stLoaded γ st) ∗ ciOwner ci b ∗ applyMetaAt γ γB P bl b -∗
        Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hat⟩ HΦ
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  iapply (hC ci γ.ci b (⊤ \ ↑applyN) (readView γ) (metaSlot γB P bl)
      iprop(token γ.pend ∗ metaSlot γB P bl)) $$ [Hown Hslot] [HΦ Hst]
  · iframe Hpkg Hci Hown Hmb Hslot
  iapply ci_get_au γ ci b st hp (fun v => iprop(metaSlot γB P bl -∗ Φ v)) $$ Hinv Hst
  iintro Hst Hown Hslot
  iapply HΦ
  iframe Hst Hown
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `ci.UnsafeConsistentIndex()` by the apply thread, holding the batch lock's token `γ.pend`
(its unlocked reads hold it with the meta reader's slot: `applyMetaAt`): `ciEff`, loading `ci` if
it was 0. -/
theorem wp_ci_unsafeGet (hU : consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (b : GoInterface) (st : ApplyState) (hp : st.pending = false) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci ∗ inv applyN (consInv γ) ∗ applyThread γ st ∗ applyBackend γ ci b ∗
      token γ.pend) -∗
      (applyThread γ (stLoaded γ st) ∗ applyBackend γ ci b ∗ token γ.pend -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe, Htok⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %P, %bl, %Hn, Hat⟩
  iunfold applyMetaAt at Hat
  icases Hat with ⟨%Hb, Hslot, #Hmb⟩
  iapply (hU ci γ.ci b (⊤ \ ↑applyN) (readView γ) (metaSlot γB P bl)
      iprop(token γ.pend ∗ metaSlot γB P bl)) $$ [Hown Htok Hslot] [HΦ Hst]
  · iframe Hpkg Hci Hown Hmb Htok Hslot
  iapply ci_get_au γ ci b st hp (fun v => iprop((token γ.pend ∗ metaSlot γB P bl) -∗ Φ v))
    $$ Hinv Hst
  iintro Hst Hown ⟨Htok, Hslot⟩
  iapply HΦ
  iframe Hst Htok
  iunfold applyBackend
  iframe Hown
  iunfold applyMeta
  iexists γB, P, bl
  isplitr
  · ipureintro; exact Hn
  iunfold applyMetaAt
  isplitr
  · ipureintro; exact Hb
  iframe Hslot Hmb

/-- `ci.ConsistentIndex()` by the apply thread: `ciEff`, loading `ci` if it was 0. -/
theorem wp_ci_get (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (b : GoInterface) (st : ApplyState) (hp : st.pending = false) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci ∗ inv applyN (consInv γ) ∗ applyThread γ st ∗ applyBackend γ ci b) -∗
      (applyThread γ (stLoaded γ st) ∗ applyBackend γ ci b -∗ Φ #(ciEff γ st.k)) -∗
      WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex"))
        (Val #())) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hbe⟩ HΦ
  iunfold applyBackend at Hbe
  icases Hbe with ⟨Hown, Hmb⟩
  iunfold applyMeta at Hmb
  icases Hmb with ⟨%γB, %P, %bl, %Hn, Hat⟩
  iapply (wp_ci_getAt hC γ ci γB P bl b st hp) $$ [Hst Hown Hat] [HΦ]
  · iframe Hpkg Hci Hinv Hst Hown Hat
  iintro ⟨Hst, Hown, Hat⟩
  iapply HΦ
  iframe Hst
  iunfold applyBackend
  iframe Hown
  iunfold applyMeta
  iexists γB, P, bl
  iframe Hat
  ipureintro; exact Hn

/-- The post-lock hook's `ci.SetConsistentIndex(i, t)`, holding the batch lock's token, for
the entry `i = p + 1`: its writes are now in flight. -/
theorem wp_ci_hookSet (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t : w64) (hp : st.pending = false)
    (hi : i = st.p + 1) (hlt : uint.Z st.p < uint.Z i) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci ∗ inv applyN (consInv γ) ∗ applyThread γ st ∗ token γ.pend) -∗
      (applyThread γ { st with k := i, pending := true } -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Htok⟩ HΦ
  iapply (hS ci γ.ci i t) $$ [] [HΦ Hst Htok]
  · iframe Hpkg Hci
  iapply hook_set_au γ st i _ hp hi hlt $$ Hinv Hst Htok
  iintro Hst
  iapply HΦ $$ Hst

/-- The deferred `ci.SetConsistentIndex(i, t)` of `applyEntryNormal`, outside the batch lock,
for a processed entry `i` above `ci`. -/
theorem wp_ci_advance (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (st : ApplyState) (i t : w64) (hp : st.pending = false)
    (hle : uint.Z i ≤ uint.Z st.p) (hlt : uint.Z (ciEff γ st.k) < uint.Z i) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI ci γ.ci ∗ inv applyN (consInv γ) ∗ applyThread γ st) -∗
      (applyThread γ { st with k := i } -∗ Φ #()) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #i)) (Val #t)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst⟩ HΦ
  iapply (hS ci γ.ci i t) $$ [] [HΦ Hst]
  · iframe Hpkg Hci
  iapply ci_advance_au γ st i hp hle hlt _ $$ Hinv Hst
  iintro Hst
  iapply HΦ $$ Hst

end derived

end metaRd

end defs

end EtcdGrove
end Perennial
