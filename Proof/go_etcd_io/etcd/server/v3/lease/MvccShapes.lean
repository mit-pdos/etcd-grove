/-
**The update shapes the server and the lessor hand to mvcc's API, and the critical-section
contract** (strict M1, 2026-11-05; the frozen draft `notes/mvcc-api-clients/ServerSpecs.lean`, §1
and §4's `csContractA`, landed as drafted, namespace `srvApi`): `Write`'s begin (`auBegin`), a
read's (`auRead`), `Txn.End`'s two nested updates (`auEnd`), the snapshot's (`auSnap`), `Compact`'s
(`auCompact`) and `Restore`'s (`auRestore`), and the critical-section contract over the API's
`hookRun` (`csContractA`; txn's `csA` is it). Here, below the lessor, because `lessor.Revoke`'s spec
takes `auBegin`/`auEnd` and `csContractA`; the server's store invariant and builders are
`etcdserver/KVStoreApi.lean`. (M1: `auSnap` without the draft's `σ.crev = -1`, as the API's
`mvccImage_snapshot.law`.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace srvApi
open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

/-- **etcd's backend of a real instance, as mvcc's storage** (strict M1, phase A of the API over its
storage abstraction, 2026-11-06): the server and the lessor chose etcd's backend, so their
statements name a real instance `d : KBReal` and mvcc's storage at it, `etcdStorage d` (shown `↑d`),
the backend's own names (`d.γB`, `d.P`, `d.be`, `d.gx`) for what they write directly. -/
instance : Coe mvcc.KBReal MvccStorage := ⟨etcdStorage⟩

attribute [coe] etcdStorage

/-! ## 0. The pure part -/

/-- The writer's view of the state: the state at `(log, crev)` with nothing pending. -/
def stAt (log : mvcc.Log) (c : Int) : MvccState := ⟨log, c, none⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! ## 1. The atomic updates the server hands to mvcc, by shape (round 16: with the receipts) -/

/-- `Write`'s begin update (and `mvccDeleter`'s), committing to `X` at the state `σ₀`. -/
def auBegin (γ : MvccName) (σ₀ : MvccState) (X : IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
    <{ ⌜σ.pending = none⌝ ∗ mvccState γ σ, COMM ⌜σ = σ₀⌝ ∗ X }>)

/-- A read's update (`Read`, `Rev`, `FirstRev`, `Range`), committing to `Q σ`. -/
def auRead (γ : MvccName) (Q : MvccState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
    <{ mvccState γ σ, COMM Q σ }>)

/-- `Txn.End`'s two nested updates of a write transaction begun at `σ₀` with `pend`, to `Y`; the
notify step gives the receipt of the history it makes (round 16). -/
def auEnd (γ : MvccName) (σ₀ : MvccState) (pend : List mvcc.Change) (Y : IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
    <{ ⌜σ = σ₀⌝ ∗ mvccState γ (σ.notify pend) ∗ ⧖ (mvcc.logCh (σ.log ++ [pend])), COMM
        AU <{ ∃∃ (σ' : MvccState), mvccState γ σ' }> @ ⊤ \ ↑mvccN, ∅
          <{ ⌜σ' = σ₀.notify pend⌝ ∗ mvccState γ σ'.commitPending, COMM Y }> }>)

/-- **`mvccImage_snapshot.law`'s update**: at a state with nothing pending, left unchanged,
committing to `Φ σ`. Its atomic precondition says so, so a reader's update (`auRead`) does not give
it by monotonicity: the builder shows `pending = none` from the writer's half, at every access.
(M1, 2026-11-05: the draft's `σ.crev = -1` dropped with the law's, the backend's `Snapshot` axiom
strengthened; the draft's header.) -/
def auSnap (γ : MvccName) (Φ : MvccState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
    @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }>)

/-- `Compact(rev)`'s update. -/
def auCompact (γ : MvccName) (rev : w64) (Q : MvccState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
    <{ mvccState γ (if σ.crev < sint.Z rev ∧ sint.Z rev ≤ (σ.rev : Int)
          then σ.compactTo (sint.Z rev) else σ), COMM Q σ }>)

/-- `Restore`'s update to `σ'`, which gives the restored history's receipt (round 16). -/
def auRestore (γ : MvccName) (σ' : MvccState) (Q : MvccState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.log <+: σ'.log ∧ σ.crev ≤ σ'.crev⌝ }>
      @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ' ∗ ⧖ (mvcc.logCh σ'.log), COMM Q σ }>)

/-- **The critical-section contract** over the API's `hookRun` (one definition: txn's `csA` is it;
the cross-review's §8: to live beside `hookRun` in the API). (I-L; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623)
The hook's run lent `BL`, the storage's batch-lock read: the real `rtHeldBL` on every server path, the default `True`
only where the hook does not read. -/
def csContractA (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF)
    (BL : Loc → backend.RView → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q BL ∗ (Q ={⊤}=∗ P ∗ Post))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
open Iris.ProofMode

/-- **A begin update's payload, weakened** (at its commit; item 7b F3: `X` to `winWit … -∗ X` at no window). -/
theorem auBegin_wand (γ : MvccName) (σ₀ : MvccState) (X X' : IProp GF) :
    auBegin γ σ₀ X ⊢ (X -∗ X') -∗ auBegin γ σ₀ X' := by
  iintro Hau Hw
  iunfold auBegin at Hau
  iunfold auBegin
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%x, Hx, Hcl⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x
  iframe Hx
  isplit
  · iintro Hx
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hx with Hau
    imodintro
    iframe Hau Hw
  · iintro Hx
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ Hx with ⟨%Hσ, HX⟩
    imodintro
    iframe
    isplitr
    · ipureintro; exact Hσ
    iapply Hw $$ HX

/-- **A begin update's payload under a premise it does not need** (item 7b F3: `lease.winWit … none …`, which is
`True`). -/
theorem auBegin_pre (W : IProp GF) (γ : MvccName) (σ₀ : MvccState) (X : IProp GF) :
    auBegin γ σ₀ X ⊢ auBegin γ σ₀ iprop(W -∗ X) := by
  iintro Hau
  iapply (auBegin_wand γ σ₀ X) $$ Hau
  iintro HX -; iexact HX

/-- **An end update's payload, weakened** (the inner update's commit; moved from the apply package's
`KVBuild.lean`, (S), 2026-12-08, so that the lessor's `Revoke` clause can use it). -/
theorem auEnd_wand (γ : MvccName) (σ₀ : MvccState) (pend : List mvcc.Change) (Y Y' : IProp GF) :
    srvApi.auEnd γ σ₀ pend Y ⊢ (Y -∗ Y') -∗ srvApi.auEnd γ σ₀ pend Y' := by
  iintro Hau Hw
  iunfold srvApi.auEnd at Hau
  iunfold srvApi.auEnd
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%x, Hx, Hcl⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x
  iframe Hx
  isplit
  · iintro Hx
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hx with Hau
    imodintro
    iframe Hau Hw
  · iintro Hx
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ Hx with Hin
    imodintro
    iauintro
    ihave Hacc := aupd_aacc $$ Hin
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%y, Hy, Hcl⟩
    imodintro
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists y
    iframe Hy
    isplit
    · iintro Hy
      icases Hcl with ⟨Hab, -⟩
      imod Hab $$ Hy with Hin
      imodintro
      iframe Hin Hw
    · iintro Hy
      icases Hcl with ⟨-, Hco⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
      imod Hco $$ Hy with HY
      imodintro
      iapply Hw $$ HY

omit package_sem in
/-- (D67 step 3b) **A critical-section contract at the default lends any read** (`hookRun_lend`): the boundary of
a caller not yet ported to the real read. -/
theorem csContractA_lend (P : IProp GF) (f : GoFunc) (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF) :
    csContractA P f Pre Q Post ⊢ csContractA P f Pre Q Post BL := by
  unfold csContractA
  iintro ⟨Hpre, Hrun, Hcl⟩
  ihave Hrun := mvcc.api.hookRun_lend P f Pre Q BL $$ Hrun
  iframe

end lemmas

end srvApi
end EtcdGrove
end Perennial
