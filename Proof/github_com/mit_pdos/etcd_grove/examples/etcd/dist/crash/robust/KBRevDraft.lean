/- Lean-first (no Rocq counterpart).

(d4 hSC, KBREV, 2026-12-11) SCRATCH, not for landing: the fix of `dataKBRev`/`dataKBRen` (#92 7623341998, E
7623351934). The move of the payload to a renamed image `Ds` takes the run's index-indexed floor resource `Q x`
(at the member's keyed client `kbQ κ x`: the stored index's authority `monoNatAuthOwn κ.q 1 x` and the key's phase
lower bound `monoNatLbOwn κ.ph 1`) and returns it at `max x (idx Ds)`. Go: `RecoverSnapshotBackend` (etcd fork
`server/storage/backend.go:106-119`) renames `<j>.snap.db` onto `db` after `oldbe.Close()` (:117), whose stopped batch
lock gives back its client resources (`backend.Close.spec`'s `bStopView`), the lock's `metaTMR … Q` at the closed data's
stored index among them; nothing holds the authority between `Close` and `OpenSnapshotBackend`.

Checked here:
- `kbRunK_renQ`: the new move law at the member's keyed payload, from the image map at the key's names (the born arm's
  `bkImgAny`) at a non-zero index;
- `m5KBRevQ`: the new `dataKBRev` at M5's keyed client, given a conversion of the client's image certificate
  (`srvImageM`, the network's) into the key's image map, under a persistent resource `R` (`hImg`: part (b), open);
- `m5KBRevQ_take`: the refuted state of `m5KBRev_refute` now steps: the move at `x < idx Dj` returns `Q (idx Dj)`;
- `kbRenQ_recTake`: the consumer's agreement chain at the rename's commit: `Q` at the closed data's index `x` (the
  stopped lock's) below `j` comes back at `j`, the index the snapshot backend's lock opens at.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.M5Cl

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kbrev
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Classical in
/-- **Proposed `kbRenB`**: the move to `Ds` takes the floor resource `Q x` and returns it at `max x (idx Ds)`. -/
def kbRenQ (KBc : Data → Data → IProp GF) (idx : Data → Nat) (Q : Nat → IProp GF) (Ds : Data) : IProp GF :=
  iprop(□ ∀ (Dl Dn : Data) (x : Nat), ⌜idx Dn ≤ idx Ds⌝ -∗ KBc Dl Dn -∗ Q x ==∗
    KBc (if Ds = Dn then Dl else Dn) Ds ∗ Q (max x (idx Ds)))

instance kbRenQ_persistent (KBc : Data → Data → IProp GF) (idx : Data → Nat) (Q : Nat → IProp GF) (Ds : Data) :
    Persistent (kbRenQ KBc idx Q Ds) := by
  unfold kbRenQ; infer_instance

/-- **The member's floor resource at a key** (`DataCl.Q` at `atK γ κ`): the stored index's authority and the key's phase
past `wal.Create`'s shot (a restart's key is born at its first open, `kbRun_rekeyF`, phase 2). -/
def kbQ (c : SrvCKey) (x : Nat) : IProp GF := iprop(monoNatAuthOwn c.q 1 x ∗ monoNatLbOwn c.ph 1)

open Classical in
/-- **The new move at the member's keyed payload**: from the key's image map at `Ds` (non-zero index), the payload
at any pair `(Dl, Dn)` with `idx Dn ≤ idx Ds` moves to the pair naming `Ds`, born (phase 2): the floor authority raised
to `max x (idx Ds)` mints `Ds`'s born row; the phase lower bound refutes the pre-image arm (phase 0), whose `γc` may be
unshot; a boot-data pair (phase 1) is born on the payload's own phase authority. -/
theorem kbRunK_renQ (γrun : GName) (c : SrvCKey) (Ds : Data) (hS0 : metaIdxOf Ds ≠ W64 0) :
    □ bkImgAny (srvCKeyγ c) c.2.1 Ds ⊢
      kbRenQ (kbRunK (GF := GF) γrun c) (fun D => uint.nat (metaIdxOf D)) (kbQ c) Ds := by
  iintro #Hi
  simp only [kbRenQ]
  iintro !> %Dl %Dn %x %hS HK Hq
  unfold kbQ
  icases Hq with ⟨Hq, #Hph1⟩
  imod mono_nat_own_update (γ := c.q) (max x (uint.nat (metaIdxOf Ds))) (Nat.le_max_left _ _) $$ Hq
    with ⟨Hq, #Hlb⟩
  ihave #HlbS := monoNatLbOwn_le (γ := c.q) (uint.nat (metaIdxOf Ds)) (Nat.le_max_right _ _) $$ Hlb
  have hlS : Robust.dbLive Ds := dbLive_of_metaIdxOf hS0
  have hDl' : (if Ds = Dn then Dl else Dn) = Dl ∨ (if Ds = Dn then Dl else Dn) = Dn := by
    by_cases h : Ds = Dn <;> simp [h]
  unfold kbRunK
  icases HK with ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, HA⟩
  have hpf' : pf ≤ uint.nat (metaIdxOf (if Ds = Dn then Dl else Dn)) ∧ pf ≤ uint.nat (metaIdxOf Ds) := by
    rcases hDl' with h | h <;> rw [h] <;> omega
  unfold kbArm
  icases HA with (%h0 | ⟨#Hk, (%h1 | ⟨%h2, #Hbl, #Hbn⟩)⟩)
  · -- phase 0: refuted by the phase lower bound
    obtain ⟨rfl, -⟩ := h0
    ihave %hv := monoNatLbOwn_valid c.ph 1 0 1 $$ Hph Hph1
    iexfalso; ipureintro; omega
  · -- phase 1: born at `Ds` (1 → 2), the fallback boot data
    obtain ⟨rfl, hbl, hbn, hlv⟩ := h1
    have hbl' : bkBootData (if Ds = Dn then Dl else Dn) := by
      rcases hDl' with h | h <;> rw [h]
      · exact hbl
      · exact hbn
    imod mono_nat_own_update (γ := c.ph) 2 (by omega) $$ Hph with ⟨Hph, -⟩
    imod kbBorn_boot c _ hbl' with #Hbl
    imodintro
    isplitl [Hp Hph Hpf]
    · iexists γc, 2, pf
      iframe Hp Hph Hpf
      isplitr; · ipureintro; exact hpf'
      iright; iframe Hk; iright
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, fun _ => hlS⟩
        rw [kbIdx0_boot hbl']; exact Nat.zero_le _
      iframe Hbl
      unfold kbBorn
      iframe HlbS
      ileft; iexact Hi
    · iframe Hq Hph1
  · -- phase 2: `Ds` born by the image and the raised floor
    obtain ⟨rfl, ho⟩ := h2
    have hord : kbOrd (if Ds = Dn then Dl else Dn) Ds := by
      by_cases h : Ds = Dn
      · subst h; simp only [ite_true]; exact ho
      · simp only [h, ite_false]; exact ⟨hS, fun _ => hlS⟩
    imodintro
    isplitl [Hp Hph Hpf]
    · iexists γc, 2, pf
      iframe Hp Hph Hpf
      isplitr; · ipureintro; exact hpf'
      iright; iframe Hk; iright
      isplitr
      · ipureintro; exact ⟨rfl, hord⟩
      isplitr
      · rcases hDl' with h | h <;> rw [h]
        · iexact Hbl
        · iexact Hbn
      unfold kbBorn
      iframe HlbS
      ileft; iexact Hi
    · iframe Hq Hph1

/-- **The consumer's agreement chain at the rename's commit** (`dataRen_step`/`dataRen_stepL`'s move, at the payload
resynced to the closed data `(Dn, Dn)`): the floor resource at the closed data's index (the stopped lock's `Q m.1`,
`recClosedAt` agreeing with `Dn`), below the image's (`RecoverSnapshotBackend`'s `m.1 < j`, `backend.go:111`), comes
back at the image's index: what the snapshot backend's lock opens with (`metaTMR … Q` at the stored `j`). -/
theorem kbRenQ_recTake (KBc : Data → Data → IProp GF) (idx : Data → Nat) (Q : Nat → IProp GF) (Dn Ds : Data)
    (h : idx Dn ≤ idx Ds) :
    kbRenQ KBc idx Q Ds ∗ KBc Dn Dn ∗ Q (idx Dn) ⊢ |==> KBc Dn Ds ∗ Q (idx Ds) := by
  iintro ⟨#Hm, HK, Hq⟩
  iunfold kbRenQ at Hm
  ihave H := Hm $$ %Dn %Dn %(idx Dn) %h HK Hq
  imod H with ⟨HK, Hq⟩
  rw [Nat.max_eq_right h]
  simp only [ite_self]
  imodintro
  iframe HK Hq

end kbrev
end bkImage

namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust
open backend storage

section m5q
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **Proposed `dataKBRev`** (`Q` is the proposed field `DataCl.Q`; here a parameter). -/
def dataKBRevQ (cl : DataCl etcdDistGF) (Q : Nat → IProp etcdDistGF) (D : backend.Data) (i b : w64) :
    IProp etcdDistGF :=
  iprop(□ ∀ (j : w64) (Dj : backend.Data), ⌜uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ cl.imgC j Dj -∗
    bkImage.kbRenQ cl.KBc cl.idx Q Dj)

instance dataKBRevQ_persistent (cl : DataCl etcdDistGF) (Q : Nat → IProp etcdDistGF) (D : backend.Data) (i b : w64) :
    Persistent (dataKBRevQ cl Q D i b) := by
  unfold dataKBRevQ; infer_instance

/-- The run's key at the stores' names, unfolded. -/
abbrev m5κ (C : MemberCl) (n : CompRN etcdDistGF) : bkImage.SrvCKey :=
  ((C.γ.cl, C.γ.boot), n.ρo, n.γq, n.γpf, n.γph)

/-- **The new `dataKBRev` at M5's keyed client**, given part (b): the client's image certificate (the network's
`srvImageM C.γ`) gives the key's image map under a persistent resource `R` the restart holds (`hImg`, open). -/
theorem m5KBRevQ (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF)
    (D : backend.Data) (i b : w64) (R : IProp etcdDistGF)
    (hImg : ∀ (j : w64) (Dj : backend.Data), j ≠ W64 0 →
      R ∗ (m5Cl L0 C).imgC j Dj ⊢
        bkImage.bkImgAny (hG := ⟨G, atCtx L0⟩) (bkImage.srvCKeyγ (m5κ C n)) n.ρo Dj) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
    □ R ⊢ dataKBRevQ (m5Key (m5Cl L0 C) C N n) (bkImage.kbQ (m5κ C n)) D i b := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
  iintro #HR
  unfold dataKBRevQ
  iintro !> %j %Dj %hj Hc
  ihave #Hc : srvImageM C.γ j Dj $$ [Hc]
  · iexact Hc
  have hj0 : j ≠ W64 0 := by
    intro h; have h1 := hj.1; rw [h] at h1; word
  ihave %hrec := dataImgRec_of_srvImageM (m5Key (m5Cl L0 C) C N n) C.γ (fun _ _ => rfl) (m5Cl_idx L0 C) j Dj hj0
    $$ Hc
  have hS0 : bkImage.metaIdxOf Dj ≠ W64 0 := by
    intro h
    have h2 := hrec.2
    simp only [m5Key, DataClF.atK, m5Cl, bkImage.kbRunClF] at h2
    rw [h] at h2
    apply hj0; word
  ihave #Hi := hImg j Dj hj0 $$ [HR Hc]
  · iframe HR Hc
  ihave H := bkImage.kbRunK_renQ (GF := etcdDistGF) N.γkb (m5κ C n) Dj hS0 $$ Hi
  iexact H

/-- **The refuted state now steps** (`m5KBRev_refute`'s premises, at the new text): the move at the floor's authority
`x < idx Dj` gives the payload at `Dj` and the floor resource at `idx Dj`. -/
theorem m5KBRevQ_take (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF)
    (D : backend.Data) (i b j : w64) (Dj Dl Dn : backend.Data) (x : Nat)
    (hj : uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j)
    (hx : x < (m5Cl L0 C).idx Dj) (hn : (m5Cl L0 C).idx Dn ≤ (m5Cl L0 C).idx Dj) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
    dataKBRevQ (m5Key (m5Cl L0 C) C N n) (bkImage.kbQ (m5κ C n)) D i b ∗ (m5Cl L0 C).imgC j Dj ∗
      (m5Key (m5Cl L0 C) C N n).KBc Dl Dn ∗ bkImage.kbQ (m5κ C n) x ⊢
      |==> (∃ Dl', (m5Key (m5Cl L0 C) C N n).KBc Dl' Dj) ∗ bkImage.kbQ (m5κ C n) ((m5Cl L0 C).idx Dj) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
  iintro ⟨#Hr, Hi, HK, Hq⟩
  unfold dataKBRevQ
  ihave #Hm := Hr $$ %j %Dj %hj Hi
  iunfold bkImage.kbRenQ at Hm
  ihave H := Hm $$ %Dl %Dn %x %hn HK Hq
  imod H with ⟨HK, Hq⟩
  have hm : max x ((m5Key (m5Cl L0 C) C N n).idx Dj) = (m5Cl L0 C).idx Dj := Nat.max_eq_right (Nat.le_of_lt hx)
  rw [hm]
  imodintro
  iframe Hq
  iexists _
  iexact HK

end m5q
end Robust
end etcd_dist
end EtcdGrove
end Perennial
