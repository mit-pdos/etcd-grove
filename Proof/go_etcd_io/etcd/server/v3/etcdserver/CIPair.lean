/-
**The server's consistent-index pair predicate** (keepfix-d, 2026-11-27, row 7a of
`~/coordinator-notes/plans/keepfix-d-design.md`, approved): the predicate the server's consistent index
keeps of every stored non-zero pair, and the image certificate's term row (`srvImage`, `InvImage.lean`).
(keepfix (c), 2026-11-28, `keepfix-c-design.md` rev 2 §1b, approved) The consistent index keeps the triple
predicate `srvCITriple` (`isCI ci γ (srvCITriple cl)`): the pair's, the raft term saved with it non-zero and
certified (`srvRtCert`). Lean-first (no Rocq counterpart).

The pair `(k, t)` a backend commit saves is one the apply thread applied (or loaded from a backend whose
image carries the row), so the boot step's snapshot label `(ci, t)` (the fork's `catchUpWithBackend`) is a
committed entry.
-/
module

public import Spec.go_etcd_io.raft.v3.Api
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The server's consistent-index pair predicate** (keepfix-d): `t` is the term of the committed entry at
index `k` of the cluster `cl`'s log (persistent). The pair `(k, t)` a backend commit saves is one the apply
thread applied, so the boot step's snapshot label `(ci, t)` is a committed entry. -/
def srvCIPair (cl : Cluster) (k t : w64) : IProp GF :=
  iprop(∃ (l : List LogEntry) (e : LogEntry), isCommittedLogLb cl l ∗
    ⌜0 < uint.nat k ∧ l[uint.nat k - 1]? = some e ∧ e.term = t⌝)

instance srvCIPair_persistent (cl : Cluster) (k t : w64) :
    Persistent (srvCIPair (GF := GF) cl k t) := by
  unfold srvCIPair; infer_instance

/-- (keepfix (c)) **A raft term certified for an index**: raft had committed the log through some `c ≥ k` at a
term `≤ rt` (`committedAtTerm`, which with N1 also says `rt` is within the term budget). What the raft-term key's
value `(k, rt)` and the cindex's `(k, rt)` say. Monotone in `rt` given a certificate at the larger term
(`committedAtTerm_mono_term`). -/
def srvRtCert (cl : Cluster) (k rt : w64) : IProp GF :=
  iprop(∃ c : w64, committedAtTerm cl srvClusterN rt c ∗ ⌜uint.Z k ≤ uint.Z c⌝)

instance srvRtCert_persistent (cl : Cluster) (k rt : w64) :
    Persistent (srvRtCert (GF := GF) cl k rt) := by
  unfold srvRtCert; infer_instance

/-- **The server's consistent-index triple predicate** (keepfix (c)): `(k, t)` is a committed entry
(`srvCIPair`); `rt`, the member's raft term when it applied `k`, which the boot step raises the hard state's term
to, is not 0 and is certified for `k`. Held of the cindex's fields whenever the index is not 0 (`ciPairInv`). -/
def srvCITriple (cl : Cluster) (k t rt : w64) : IProp GF :=
  iprop(srvCIPair cl k t ∗ ⌜rt ≠ W64 0⌝ ∗ srvRtCert cl k rt)

instance srvCITriple_persistent (cl : Cluster) (k t rt : w64) :
    Persistent (srvCITriple (GF := GF) cl k t rt) := by
  unfold srvCITriple; infer_instance

/-- (keepfix (c), step 1, approved 2026-11-28) **The certificate-free triple predicate**: `srvCITriple` without
`srvRtCert`: `(k, t)` a committed entry and the raft term saved with it non-zero (route (a)). Step 1 uses it
everywhere `srvCITriple` will stand (`bootOk`, `bootOkR`, `isServerCI`, `hookSpec`); step 2 swaps in `srvCITriple`
and the certified `metaTMR` at once, with the raft laws (C5). -/
def srvCITriple0 (cl : Cluster) (k t rt : w64) : IProp GF :=
  iprop(srvCIPair cl k t ∗ ⌜rt ≠ W64 0⌝)

/-- (keepfix (c), step 1) **A committed entry's term is not 0** (persistent; from raft's
`isCommittedLogLb_term_pos` with the cluster's non-empty boot log): what the backend hook needs to keep the stored
pair's row (`metaTMR`), since a save of term 0 keeps the stored term. -/
def srvTermPos (cl : Cluster) : IProp GF :=
  iprop(□ ∀ k : w64, ∀ t : w64, srvCIPair cl k t ={⊤}=∗ ⌜t ≠ W64 0⌝)

instance srvTermPos_persistent (cl : Cluster) : Persistent (srvTermPos (GF := GF) cl) := by
  unfold srvTermPos; infer_instance

instance srvCITriple0_persistent (cl : Cluster) (k t rt : w64) :
    Persistent (srvCITriple0 (GF := GF) cl k t rt) := by
  unfold srvCITriple0; infer_instance

/-- (bootstrap restart S4-A, 2026-12-02) **The server's consistent-index pair predicate**, what
`isCI ci γA.ci (srvCIP cl γA.reg γA.dn)` keeps of every stored non-zero index `k` (`ciPairInv`):
`(k, t)` a committed entry (`srvCIPair`), and the raft term `rt` saved with it non-zero, or, at a
load during the boot (raft term 0: `bootstrapBackend`'s `ci.ConsistentIndex()` log line, the
restart's later loads before `SetRaftTerm`), `k` the opened index of a registered backend every
earlier backend of which is dead (`bootIdx` over the apply protocol's registry `greg` and dead count
`gdn`, which `NewConsistentIndex`'s caller allocates first). A hook saving `k` at raft term 0 then
saves its own backend's opened index (`regd_bootIdx`), whose raft-term key is the one it was opened
with (`metaTMR_after_saveP`). Until then `srvCITriple0 cl` (`rt ≠ 0` only), which no restart that
loads a non-zero index at raft term 0 could supply. At booted states `srvCITriple0` stands as before
(`srvCIP_of_triple0`). -/
def srvCIP (cl : Cluster) (greg gdn : GName) (k t rt : w64) : IProp GF :=
  iprop(srvCIPair cl k t ∗ (⌜rt ≠ W64 0⌝ ∨ bootIdx greg gdn k))

instance srvCIP_persistent (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    Persistent (srvCIP (GF := GF) cl greg gdn k t rt) := by
  unfold srvCIP; infer_instance

/-- (S4-A) The certificate-free triple is the pair predicate's booted case. -/
theorem srvCIP_of_triple0 (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    srvCITriple0 (GF := GF) cl k t rt ⊢ srvCIP cl greg gdn k t rt := by
  unfold srvCITriple0 srvCIP
  iintro ⟨#Hp, %Hrt⟩
  iframe Hp
  ileft; ipureintro; exact Hrt

/-- (S4-A) The pair predicate at a non-zero raft term is the certificate-free triple. -/
theorem triple0_of_srvCIP (cl : Cluster) (greg gdn : GName) (k t rt : w64) (hrt : rt ≠ W64 0) :
    srvCIP (GF := GF) cl greg gdn k t rt ⊢ srvCITriple0 cl k t rt := by
  unfold srvCITriple0 srvCIP
  iintro ⟨#Hp, -⟩
  iframe Hp
  ipureintro; exact hrt

end defs

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (keepfix (c), step 1, sub-goal 1) **`srvTermPos` from the cluster**, as a law: proved in the linking modules
once raft's `isCommittedLogLb_term_pos` lands (bootlaw), passed to the proofs that need `srvTermPos` (the hooks
at boot and in the apply-time snapshot window) as a hypothesis. -/
abbrev srvTermPos_of_cluster.law : Prop :=
  ∀ cl, 0 < cl.bootLen → isCluster (GF := GF) cl srvClusterN ⊢ srvTermPos cl

end law

end EtcdGrove
end Perennial
