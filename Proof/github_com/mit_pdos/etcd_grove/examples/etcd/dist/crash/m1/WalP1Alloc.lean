/- Lean-first (no Rocq counterpart).

**W45 P1.b′: the gate's `alloc` at the member** (ledger W45 Addendum 12; I-W, I-F). `WalP1Gate.P1Iface.alloc` asks, from
the first boot's at-rest input, for the data store's `γd`, its generation `γf` (`bornPinD`), the original boot pin at a
WAL with no synced record (`walBootPin γf w0`, `¬ walSyncedPos`), the pending keep slot (`walPinPend γf`) and the rest,
`Unborn γw γf`, for `Create`. This module produces it at the real stores:

* `bootR`: the member's first-boot input, the cluster's boot bound `skelClb`, the WAL area at rest (`WalU.RestW`) and
  the born data store at rest (`RestDBw`), at an `armU` triple (what `allocB_stores_pinned` takes);
* `unbornR γw γf`: what `allocB_stores_pinned` returns once the pins and `walPinPend γf` are split out (the store's
  token `dataTokB`, at the generation `γf` names);
* `walP1_alloc_member`: `P1Iface.alloc`'s statement at `Boot := bootR …`, `Unborn := unbornR …` (`allocB_stores_pinned`,
  then `dataInvB`'s pins and `PreDB`'s slot at one `γf`, `bornPinD_agree`).

Defs tier: definitions and a ghost-update lemma over proved allocations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalP1Gate

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalP1Alloc

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section member
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The member's first-boot input** (I-W, I-F; `P1Iface.Boot` at member `i`): the cluster's boot lower bound, the WAL
area at rest and the born data store at rest, at a triple the skeleton's unborn arm admits (`armU`). -/
def bootR (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iprop(∃ (Cl : List LogEntry) (w : WalAbs) (dd : DA),
    ⌜(skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).armU Cl w dd⌝ ∗
    skelClb (memberClD c d bl).γ.cl Cl ∗ WalU.RestW (memberWalLoc (memberNameD d i)) L w ∗
    RestDBwF (memberDataNU c d bl i) img eqD w L dd)

/-- **What the allocation leaves for `Create`** (I-W, I-F; `P1Iface.Unborn` at member `i`): `allocB_stores_pinned`'s
results but the pins and the pending slot, with the data store's token (`PreDB`'s `dataTokB`) at the generation `γf`. -/
def unbornR (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF)
    (γw γf : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iprop(∃ (γd : GName) (g : DataGB) (w : WalAbs) (dd : DA),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataTokB L g ∗
    walAbsU γw (1 : Qp).half w ∗
    (WalU.FW (memberWalLoc (memberNameD d i)) L).walProbeU γw ∗
    (WalU.FW (memberWalLoc (memberNameD d i)) L).walInvU γw ∗
    dataAbsU γd (1 : Qp).half dd ∗
    (FDB (memberDataNU c d bl i) img eqD p L).isDataStoreU γd ∗
    (FDB (memberDataNU c d bl i) img eqD p L).dataInvU γd ∗
    WalU.PreW L γw ∗
    WalU.walUnlentU (hG := ⟨G, atCtx L⟩) γw ∗
    (FDB (memberDataNU c d bl i) img eqD p L).preFinU γd)

/-- `FDB`'s invariant handle is `dataInvB`. -/
theorem fdb_dataInvU (c : DataNU) (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF) (γd : GName) :
    (FDB c img eqD p L).dataInvU γd ⊢ dataInvB c img eqD L γd := .rfl

/-- … and back. -/
theorem fdb_dataInvU' (c : DataNU) (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (L : GooseLocalGS etcdDistGF) (γd : GName) :
    dataInvB c img eqD L γd ⊢ (FDB c img eqD p L).dataInvU γd := .rfl

/-- **`P1Iface.alloc` at the member** (I-W, I-F; P1.b′): from `bootR`, both stores allocated (`allocB_stores_pinned`);
the data store's `γf` and boot pin read off its persistent handle (`dataInvB`: a WAL with no synced record), the pending
slot taken from `PreDB` at the same `γf` (`bornPinD_agree`), the rest `unbornR γw γf`. -/
theorem walP1_alloc_member_permit (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (Hd : d.WellFormed)
    (L : GooseLocalGS etcdDistGF) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ bootR c d bl i img eqD L ={E}=∗ ∃ (γd γf γw : GName) (w0 : WalAbs), bornPinD γd γf ∗ walBootPin γf w0 ∗
      ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗ walPinPend γf ∗ runPermitB γf ∗
      unbornR c d bl i img eqD p L γw γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iintro HB
  iunfold bootR at HB
  icases HB with ⟨%Cl, %w, %dd, %hU, Hcl, Hw, Hd0⟩
  imod allocB_stores_pinned c d bl i img eqD p Hd L w dd E Cl hU $$ Hcl Hw Hd0
    with ⟨%γw, %γd, Hwa, Hpr, Hwi, Hda, His, Hdi, Hpw, Hpd, HU, Hpf⟩
  ihave #Hdi' := fdb_dataInvU (memberDataNU c d bl i) img eqD p L γd $$ Hdi
  ihave Hdi := fdb_dataInvU' (memberDataNU c d bl i) img eqD p L γd $$ Hdi'
  iunfold dataInvB at Hdi'
  icases Hdi' with ⟨%γf, %g0, %w0, #Hbd, %hp, -, #Hbp⟩
  iunfold PreDB at Hpd
  icases Hpd with ⟨%γf', %g, #Hbd', %hg, Htok, ⟨Hpend, Hpermit⟩, -⟩
  ihave %he := bornPinD_agree γd γf' γf $$ Hbd' Hbd
  subst γf'
  imodintro
  iexists γd, γf, γw, w0
  iframe Hbd Hbp Hpend Hpermit
  isplitr
  · ipureintro; exact hp.2.2
  iunfold unbornR
  iexists γd, g, w, dd
  iframe Hbd Htok Hwa Hpr Hwi Hda His Hdi Hpw HU Hpf
  ipureintro; exact hg

/-- Original WAL interface for callers without a defragmentation cell. -/
theorem walP1_alloc_member (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU etcdDistGF) (Hd : d.WellFormed)
    (L : GooseLocalGS etcdDistGF) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ bootR c d bl i img eqD L ={E}=∗ ∃ (γd γf γw : GName) (w0 : WalAbs), bornPinD γd γf ∗ walBootPin γf w0 ∗
      ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗ walPinPend γf ∗
      unbornR c d bl i img eqD p L γw γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iintro Hboot
  imod walP1_alloc_member_permit c d bl i img eqD p Hd L E $$ Hboot
    with ⟨%γd, %γf, %γw, %w0, Hbd, Hbp, Hno, Hpend, -, Hu⟩
  imodintro
  iexists γd, γf, γw, w0
  iframe Hbd Hbp Hno Hpend Hu

end member

end WalP1Alloc
end Skel
end etcd_dist
end EtcdGrove
end Perennial
