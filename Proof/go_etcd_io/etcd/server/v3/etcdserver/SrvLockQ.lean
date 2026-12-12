/- Lean-first (no Rocq counterpart).

**The server's batch-lock row `Q`: the stored index's floor, one per lock generation** (I-L step 5; ledger
2026-12-12, "I-L step 5, the server's lock at `srvLockQ`"). `metaTMR`'s index-indexed row `Q` at the server's batch
lock is the authority of a mono-nat ghost `γq` at the stored index (`kbIcLaw_floor`'s `Q`): every save moves it up
(`srvLockQ_mono`, the hooks' `hQ` through `bootQMono`), and the certificate law's order half reads it. Each open
allocates its own `γq` at the stored index it opens at (`srvLockQ_alloc`, with the lower bound the data payload keeps):
`applySnapshot` never holds the old backend's lock, so a floor cannot move from one lock to the next, and the old lock's
floor keeps moving at its own saves (no retired arm). The image row of kveq-data `3ea472fa927`'s `lockImg` is not here
(the ledger's findings 1 and 2: the buckets move under the same stored index between saves).

Defs tier. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Perennial.Ghost.MonoNat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-L) **The server's batch-lock row at the stored index `a`**: the authority of the lock generation's floor `γq`
at `a` (`kbIcLaw_floor`'s `Q`). -/
def srvLockQ (γq : GName) (a : w64) : IProp GF := monoNatAuthOwn γq 1 (uint.nat a)

instance srvLockQ_timeless (γq : GName) (a : w64) : Timeless (srvLockQ (GF := GF) γq a) := by
  unfold srvLockQ; infer_instance

/-- (I-L) **The row moves up with every save** (the hooks' mover, `metaTMR_after_save`'s `hQ`). -/
theorem srvLockQ_hQ (γq : GName) :
    ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ srvLockQ (GF := GF) γq a ==∗ srvLockQ γq b) := by
  iintro !> %a %b %hab Ha
  unfold srvLockQ
  imod mono_nat_own_update (uint.nat b) (by word) $$ Ha with ⟨Ha, -⟩
  imodintro
  iexact Ha

/-- (I-L) The row at every backend's names, as `bootstrap`'s callers pass it (`bootQMono`). -/
theorem srvLockQ_mono (γq : GName) : bootQMono (GF := GF) (fun _ => srvLockQ γq) := fun _ => srvLockQ_hQ γq

/-- (I-L) **A lock generation's floor, allocated at the stored index `a` it opens at**: the row, and the lower bound the
data payload keeps (`kbIcLaw_floor`'s `hKB`). -/
theorem srvLockQ_alloc (a : w64) :
    ⊢ |==> ∃ γq : GName, srvLockQ (GF := GF) γq a ∗ monoNatLbOwn γq (uint.nat a) := by
  unfold srvLockQ
  iapply mono_nat_own_alloc

/-- (I-L) The row's lower bound at its index. -/
theorem srvLockQ_lb (γq : GName) (a : w64) :
    srvLockQ (GF := GF) γq a ⊢ srvLockQ γq a ∗ monoNatLbOwn γq (uint.nat a) := by
  unfold srvLockQ
  iintro Ha
  ihave #Hlb := monoNatLbOwn_get γq 1 (uint.nat a) $$ Ha
  iframe Ha Hlb

end defs

end EtcdGrove
end Perennial
