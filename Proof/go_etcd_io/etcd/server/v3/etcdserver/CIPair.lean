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

/-- (keepfix (c) step 2, 2026-12-10) **A raft term covering a log length** (persistent): raft had committed the log
through some `c ≥ n` at a term `≤ rt` (`committedAtTerm`). What a batch's raft term gives the entries it carries
(`rnRtOk`), and the apply thread's mirror of the raft term the entries it applies: `srvRtCert` of each of them
(`srvRtCert_of_cov`). -/
def srvRtCov (cl : Cluster) (rt : w64) (n : Nat) : IProp GF :=
  iprop(∃ c : w64, committedAtTerm cl srvClusterN rt c ∗ ⌜(n : Int) ≤ uint.Z c⌝)

instance srvRtCov_persistent (cl : Cluster) (rt : w64) (n : Nat) :
    Persistent (srvRtCov (GF := GF) cl rt n) := by
  unfold srvRtCov; infer_instance

/-- (keepfix (c) step 2) **A raft term's own certificate, or 0** (persistent): what a batch's raft term carries
(`rnRtOk`: 0, or a term that committed the log through some index) and the apply thread's mirror keeps; the term
budget a certificate needs to move up to it (`srvRtCert_rtMax`). -/
def srvRtWit (cl : Cluster) (r : w64) : IProp GF :=
  iprop(⌜r = W64 0⌝ ∨ ∃ c : w64, committedAtTerm cl srvClusterN r c)

instance srvRtWit_persistent (cl : Cluster) (r : w64) : Persistent (srvRtWit (GF := GF) cl r) := by
  unfold srvRtWit; infer_instance

/-- (keepfix (c) step 2, T5/T6, approved coordinator-E #84 7582099257) **The certificate of a stored raft-term key**
`r` (the backend meta key `consistentIndexRaftTerm`, `metaRaftTermOf`): a key `(i, rt)` holds a non-zero raft term
(its only writer skips raft term 0, schema/cindex.go:83-86 at `94728676f`) certified for its index. -/
def rkCert (cl : Cluster) : Option (w64 × w64) → IProp GF
  | some (i, rt) => iprop(⌜rt ≠ W64 0⌝ ∗ srvRtCert cl i rt)
  | none => iprop(True)

instance rkCert_persistent (cl : Cluster) (r : Option (w64 × w64)) :
    Persistent (rkCert (GF := GF) cl r) := by
  cases r with
  | none => unfold rkCert; infer_instance
  | some p => obtain ⟨i, rt⟩ := p; unfold rkCert; infer_instance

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
(`srvCIP_of_triple0`). (keepfix (c) step 2, 2026-12-10, T1′: coordinator-E #84 7582099257, 7582484398) The
non-zero raft term certifies `k` (`srvRtCert`: raft committed through `k` at a term `≤ rt`), and the boot case
is only at raft term 0: `SetRaftTerm` moves a boot index to a certified term (`k ≤ γ.m0.1`, `cur_bootIdx_le`,
covered by the restart's hard state or the batch's term), so every save at a non-zero term tags the raft-term key
certified (`metaTMR`). -/
def srvCIP (cl : Cluster) (greg gdn : GName) (k t rt : w64) : IProp GF :=
  iprop(srvCIPair cl k t ∗ ((⌜rt ≠ W64 0⌝ ∗ srvRtCert cl k rt) ∨ (⌜rt = W64 0⌝ ∗ bootIdx greg gdn k)))

instance srvCIP_persistent (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    Persistent (srvCIP (GF := GF) cl greg gdn k t rt) := by
  unfold srvCIP; infer_instance

/-- (S4-A; keepfix (c) step 2: the certified triple) The triple is the pair predicate's booted case. -/
theorem srvCIP_of_triple (cl : Cluster) (greg gdn : GName) (k t rt : w64) :
    srvCITriple (GF := GF) cl k t rt ⊢ srvCIP cl greg gdn k t rt := by
  unfold srvCITriple srvCIP
  iintro ⟨#Hp, %Hrt, #Hc⟩
  iframe Hp
  ileft; iframe Hc; ipureintro; exact Hrt

end defs

section certs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (keepfix (c) step 2) A cover certifies every index within it. -/
theorem srvRtCert_of_cov (cl : Cluster) (rt k : w64) (n : Nat) (h : uint.Z k ≤ (n : Int)) :
    srvRtCov (GF := GF) cl rt n ⊢ srvRtCert cl k rt := by
  unfold srvRtCov srvRtCert
  iintro ⟨%c, #Hc, %Hn⟩
  iexists c; iframe Hc; ipureintro; omega

/-- (keepfix (c) step 2) A certificate certifies every index below it. -/
theorem srvRtCert_le (cl : Cluster) (j k rt : w64) (h : uint.Z j ≤ uint.Z k) :
    srvRtCert (GF := GF) cl k rt ⊢ srvRtCert cl j rt := by
  unfold srvRtCert
  iintro ⟨%c, #Hc, %Hn⟩
  iexists c; iframe Hc; ipureintro; omega

/-- (keepfix (c) step 2) A committed pair's index is not 0. -/
theorem srvCIPair_pos (cl : Cluster) (k t : w64) :
    srvCIPair (GF := GF) cl k t ⊢ ⌜0 < uint.Z k⌝ := by
  unfold srvCIPair
  iintro ⟨%l, %e, -, %Hp⟩
  ipureintro; have := Hp.1; word

/-- (keepfix (c) step 2) A cover covers less. -/
theorem srvRtCov_le (cl : Cluster) (rt : w64) (m n : Nat) (h : m ≤ n) :
    srvRtCov (GF := GF) cl rt n ⊢ srvRtCov cl rt m := by
  unfold srvRtCov
  iintro ⟨%c, #Hc, %Hn⟩
  iexists c; iframe Hc; ipureintro; omega

/-- (keepfix (c) step 2) **A cover moves up to a later term** that has a certificate of its own (its term budget,
`committedAtTerm_mono_term`). -/
theorem srvRtCov_mono_term (cl : Cluster) (old t c' : w64) (n : Nat) (h : uint.Z old ≤ uint.Z t) :
    srvRtCov (GF := GF) cl old n ⊢ committedAtTerm cl srvClusterN t c' -∗ srvRtCov cl t n := by
  unfold srvRtCov
  iintro ⟨%c, #Hc, %Hn⟩ #Ht
  iexists c
  isplitl []
  · iapply committedAtTerm_mono_term (GF := GF) cl srvClusterN old t c c' h $$ Hc Ht
  ipureintro; exact Hn

/-- (keepfix (c) step 2) A certificate moves up to a later term that has a certificate of its own. -/
theorem srvRtCert_mono_term (cl : Cluster) (k old t c' : w64) (h : uint.Z old ≤ uint.Z t) :
    srvRtCert (GF := GF) cl k old ⊢ committedAtTerm cl srvClusterN t c' -∗ srvRtCert cl k t := by
  unfold srvRtCert
  iintro ⟨%c, #Hc, %Hn⟩ #Ht
  iexists c
  isplitl []
  · iapply committedAtTerm_mono_term (GF := GF) cl srvClusterN old t c c' h $$ Hc Ht
  ipureintro; exact Hn

/-- (keepfix (c) step 2) A certificate survives the mirror's raise to `rtMax rt r` (`SetRaftTerm`). -/
theorem srvRtCert_rtMax (cl : Cluster) (k rt r : w64) :
    srvRtCert (GF := GF) cl k rt ⊢ srvRtWit cl r -∗ srvRtCert cl k (rtMax rt r) := by
  iintro #Hc #Hw
  unfold rtMax
  by_cases h : uint.Z rt < uint.Z r
  · rw [if_pos h]
    unfold srvRtWit
    icases Hw with (%h0 | ⟨%c', #Hw⟩)
    · subst h0; exfalso; revert h; word
    iapply srvRtCert_mono_term cl k rt r c' (by omega) $$ Hc Hw
  · rw [if_neg h]; iexact Hc

/-- (keepfix (c) step 2) A cover survives the mirror's raise to `rtMax rt r`. -/
theorem srvRtCov_rtMax (cl : Cluster) (rt r : w64) (n : Nat) :
    srvRtCov (GF := GF) cl rt n ⊢ srvRtWit cl r -∗ srvRtCov cl (rtMax rt r) n := by
  iintro #Hc #Hw
  unfold rtMax
  by_cases h : uint.Z rt < uint.Z r
  · rw [if_pos h]
    unfold srvRtWit
    icases Hw with (%h0 | ⟨%c', #Hw⟩)
    · subst h0; exfalso; revert h; word
    iapply srvRtCov_mono_term cl rt r c' n (by omega) $$ Hc Hw
  · rw [if_neg h]; iexact Hc

/-- (keepfix (c) step 2, law 3's bridge, #92 7581997322) **The pair and its raft-term certificate are raft's boot
law's premises** (a pure unfold): a committed log `l` holding the entry `e` of term `t` at `ci`, and raft's
certificate at `rt` of a commit through `c ≥ ci`. Stated over any heap instance (the crash proof applies it in the
crashed generation's). -/
theorem srvCIPair_rtCert_bridge (cl : Cluster) (ci t rt : w64) :
    srvCIPair (GF := GF) cl ci t ∗ srvRtCert cl ci rt ⊢
      ∃ (l : List LogEntry) (e : LogEntry) (c : w64), isCommittedLogLb cl l ∗
        committedAtTerm cl srvClusterN rt c ∗
        ⌜0 < uint.nat ci ∧ l[uint.nat ci - 1]? = some e ∧ e.term = t ∧ uint.Z ci ≤ uint.Z c⌝ := by
  unfold srvCIPair srvRtCert
  iintro ⟨⟨%l, %e, #Hl, %Hp⟩, ⟨%c, #Hc, %Hle⟩⟩
  iexists l, e, c
  iframe Hl Hc
  ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2, Hle⟩

end certs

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
