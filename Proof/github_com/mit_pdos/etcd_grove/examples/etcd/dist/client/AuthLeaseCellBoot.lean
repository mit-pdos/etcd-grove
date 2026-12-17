/-
**authlease's cell** (auth-lease S4, item 9; the handoff's design, accepted by etcd-grove-03 2026-11-18):
the driver's invariant over the client's half of the KV state (`etcdKV`), with the ghost state of
`CellModel.lean`'s `CellOk`: the leases the main thread fixed (`ids`), the revisions of the first
attachments (`ps`), the grant updates' ids (`gs`), the revocation flag (`d`), each a monotone
authority the invariant owns whole (every update is persistent with auth on, so no exclusive piece can
ride in one), and a lower bound of the state's revision (`v`, the lessor law's floor). Every update the
driver hands the server keeps it (`cell_writeAu`), and a read sees it (`cell_readAu`).
Lean-first (no Rocq counterpart).

Moved here from the authlease example's `authlease/Cell.lean` (2026-11-27): the multi-machine theorem
reuses it (names and namespace `etcd_authlease` unchanged).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseCellModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Hist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkEnv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.MonoNat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_authlease

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std go_etcd_io.etcd.server.v3.etcdserver client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The cell's ghost names. -/
structure CellNames where
  ids : GName
  ps : GName
  gs : GName
  d : GName
  v : GName
  /-- the main thread's permission for u's revocation (`0`: not yet; half with the main thread) -/
  a : GName
  /-- (the `cmp` removal's Stage B) the starting state's `changesOnce`: when it holds, every state
  of the cell writes no key twice in a revision (the members' watch condition's plan) -/
  p0 : Prop

/-- The cell's namespace. -/
def cellN : Namespace := nroot .@ "authlease_cell"

/-- The cell's authorities at `ids ps gs d` (all but `ids`, which only the main thread changes). -/
def cellAuth (γc : CellNames) (ps : List Nat) (gs : List w64) (d : Nat) : IProp GF :=
  iprop(monoListAuthOwn γc.ps 1 ps ∗ monoListAuthOwn γc.gs 1 gs ∗ monoNatAuthOwn γc.d 1 d ∗
    (⌜d = 0⌝ ∨ monoNatLbOwn γc.a 1))

instance cellAuth_timeless (γc : CellNames) (ps : List Nat) (gs : List w64) (d : Nat) :
    Timeless (cellAuth (GF := GF) γc ps gs d) := by
  unfold cellAuth; infer_instance

/-- **The cell** (persistent; see the file header). -/
def cellInv (γk : KVNames) (γc : CellNames) : IProp GF :=
  inv cellN iprop(∃ (σ : KVState) (ids : List w64) (ps : List Nat) (gs : List w64) (d : Nat),
    etcdKV γk σ ∗ monoListAuthOwn γc.ids (1 : Qp).half ids ∗ cellAuth γc ps gs d ∗ monoNatAuthOwn γc.v 1 σ.rev ∗
    (∃ a : Nat, monoNatAuthOwn γc.a (1 : Qp).half a) ∗
    ⌜CellOk σ ids ps gs d ∧ (γc.p0 → etcd_auth.changesOnce σ.changes)⌝)

instance cellInv_persistent (γk : KVNames) (γc : CellNames) :
    Persistent (cellInv (GF := GF) γk γc) := by
  unfold cellInv; infer_instance

/-- **What the cell's readers know of a state**: the cell holds at it, with lower bounds of its
ghost state and its revision, its attachments past the reader's `ps1`, its revocation flag past `d1`. -/
def cellSeen (γc : CellNames) (ps1 : List Nat) (d1 : Nat) (σ : KVState) : IProp GF :=
  iprop(∃ (ids : List w64) (ps : List Nat) (gs : List w64) (d : Nat), ⌜CellOk σ ids ps gs d ∧ ps1 <+: ps ∧ d1 ≤ d⌝ ∗
    monoListLbOwn γc.ids ids ∗ monoListLbOwn γc.ps ps ∗ monoListLbOwn γc.gs gs ∗ monoNatLbOwn γc.d d ∗
    monoNatLbOwn γc.v σ.rev)

instance cellSeen_persistent (γc : CellNames) (ps1 : List Nat) (d1 : Nat) (σ : KVState) :
    Persistent (cellSeen (GF := GF) γc ps1 d1 σ) := by
  unfold cellSeen; infer_instance

/-- The cell's namespace is inside the updates' outer mask. -/
theorem cellN_mask : (↑cellN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩⟩

/-- The mask an update's step runs in, the cell opened. -/
abbrev cellM : CoPset := ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑cellN

/-- The initial client resources after the global allocation. Only the
client gets the two fractional authorities. -/
def cellStart (γk : KVNames) (σ : KVState) : IProp GF :=
  iprop(∃ γc : CellNames,
      ⌜γc.p0 = etcd_auth.changesOnce σ.changes⌝ ∗ cellInv γk γc ∗ monoListLbOwn γc.ids ([] : List w64) ∗
      monoListLbOwn γc.ps ([] : List Nat) ∗ monoListLbOwn γc.gs ([] : List w64) ∗ monoNatLbOwn γc.d 0 ∗
      monoNatAuthOwn γc.a (1 : Qp).half 0 ∗ monoListAuthOwn γc.ids (1 : Qp).half ([] : List w64))

/-- **The cell's allocation**, from the client's half at a state without `a/x`. -/
theorem cell_alloc (γk : KVNames) (σ : KVState) (hx : mvcc.findKey xK σ.kvs = none) :
    etcdKV (GF := GF) γk σ ⊢ |={⊤}=> cellStart γk σ := by
  unfold cellStart
  iintro Hσ
  imod (mono_list_own_alloc (GF := GF) ([] : List w64)) with ⟨%γi, Hi, #Hil⟩
  ihave ⟨Hi, Hi2⟩ : monoListAuthOwn (GF := GF) γi (1 : Qp).half ([] : List w64) ∗
      monoListAuthOwn (GF := GF) γi (1 : Qp).half ([] : List w64) $$ [Hi]
  · iapply ((monoListAuthOwn_fractional (GF := GF) γi ([] : List w64)).fractional
      (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half]; iexact Hi
  imod (mono_list_own_alloc (GF := GF) ([] : List Nat)) with ⟨%γp, Hp, #Hpl⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List w64)) with ⟨%γg, Hg, #Hgl⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γd, Hd, #Hdl⟩
  imod (mono_nat_own_alloc (GF := GF) σ.rev) with ⟨%γv, Hv, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γa, Ha, -⟩
  ihave ⟨Ha1, Ha2⟩ : monoNatAuthOwn (GF := GF) γa (1 : Qp).half 0 ∗
      monoNatAuthOwn (GF := GF) γa (1 : Qp).half 0 $$ [Ha]
  · iapply ((monoNatAuthOwn_fractional (GF := GF) γa 0).fractional (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half]; iexact Ha
  imod (inv_alloc cellN ⊤ iprop(∃ (σ' : KVState) (ids : List w64) (ps : List Nat) (gs : List w64) (d : Nat),
    etcdKV γk σ' ∗ monoListAuthOwn γi (1 : Qp).half ids ∗
      cellAuth ⟨γi, γp, γg, γd, γv, γa, etcd_auth.changesOnce σ.changes⟩ ps gs d ∗
      monoNatAuthOwn γv 1 σ'.rev ∗
      (∃ a : Nat, monoNatAuthOwn γa (1 : Qp).half a) ∗
    ⌜CellOk σ' ids ps gs d ∧ (etcd_auth.changesOnce σ.changes → etcd_auth.changesOnce σ'.changes)⌝))
    $$ [Hσ Hi Hp Hg Hd Hv Ha1] with #Hinv
  · inext
    iexists σ, [], [], [], 0
    iframe Hσ Hi Hv
    isplitl [Hp Hg Hd]
    · iunfold cellAuth; iframe Hp Hg Hd; ileft; ipureintro; rfl
    isplitl [Ha1]
    · iexists 0; iexact Ha1
    · ipureintro; exact ⟨cellOk_start σ hx, id⟩
  imodintro
  iexists ⟨γi, γp, γg, γd, γv, γa, etcd_auth.changesOnce σ.changes⟩
  iframe Hil Hpl Hgl Hdl Ha2 Hi2
  isplitr
  · ipureintro; rfl
  iunfold cellInv
  iexact Hinv

/-- **An update under the cell**: an update whose step, given the cell at the state it fires at and
its grant `G`, re-establishes the cell after the operation (with new authorities) and gives `Q`,
keeps it. -/
theorem cell_writeAu_core (γk : KVNames) (γc : CellNames) (op : KVOp) (G Q : KVState → IProp GF) :
    cellInv (GF := GF) γk γc ∗
      □ (∀ σ ids ps gs d, ⌜CellOk σ ids ps gs d⌝ -∗ monoListAuthOwn γc.ids (1 : Qp).half ids -∗ cellAuth γc ps gs d -∗
          G σ ={cellM}=∗ ∃ ps' gs' d', ⌜CellOk (kvOpStep op σ) ids ps' gs' d' ∧
            (etcd_auth.changesOnce σ.changes → etcd_auth.changesOnce (kvOpStep op σ).changes)⌝ ∗
            monoListAuthOwn γc.ids (1 : Qp).half ids ∗ cellAuth γc ps' gs' d' ∗ Q σ) ⊢
    □ kvAu1G γk (kvOpStep op) G Q := by
  have Hm := cellN_mask
  iintro ⟨#Hinv, #HG⟩
  imodintro
  unfold kvAu1G
  iauintro
  unfold atomic_acc
  iunfold cellInv at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %ids, %ps, %gs, %d, Hσ, Hids, Ha, Hv, Hal, %HS⟩
  obtain ⟨HS, HO⟩ := HS
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ cellM from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hids Ha Hv Hal] with -
    · inext; iexists σ, ids, ps, gs, d; iframe Hσ Hids Ha Hv Hal; ipureintro; exact ⟨HS, HO⟩
    imodintro
    iempintro
  · iintro ⟨Hσ, -, HGσ⟩
    imod Hclose2 with -
    imod HG $$ %σ %ids %ps %gs %d %HS Hids Ha HGσ with ⟨%ps', %gs', %d', %HS', Hids, Ha', HQ⟩
    imod (mono_nat_own_update (GF := GF) (γ := γc.v) (kvOpStep op σ).rev (kvOpStep_rev_le op σ)) $$ Hv
      with ⟨Hv, -⟩
    imod Hclose $$ [Hσ Hids Ha' Hv Hal] with -
    · inext; iexists (kvOpStep op σ), ids, ps', gs', d'; iframe Hσ Hids Ha' Hv Hal; ipureintro
      exact ⟨HS'.1, fun h => HS'.2 (HO h)⟩
    imodintro
    iexact HQ

/-- **An update under the cell** (`cell_writeAu_core`): an update whose step writes no key twice in
a revision (`opOnce`, the `cmp` removal's Stage B) and, given the cell at the state it fires at and
its grant `G`, re-establishes the cell after the operation (with new authorities) and gives `Q`,
keeps it. -/
theorem cell_writeAu (γk : KVNames) (γc : CellNames) (op : KVOp) (G Q : KVState → IProp GF)
    (hop : etcd_auth.opOnce op) :
    cellInv (GF := GF) γk γc ∗
      □ (∀ σ ids ps gs d, ⌜CellOk σ ids ps gs d⌝ -∗ monoListAuthOwn γc.ids (1 : Qp).half ids -∗ cellAuth γc ps gs d -∗
          G σ ={cellM}=∗ ∃ ps' gs' d', ⌜CellOk (kvOpStep op σ) ids ps' gs' d'⌝ ∗
            monoListAuthOwn γc.ids (1 : Qp).half ids ∗ cellAuth γc ps' gs' d' ∗ Q σ) ⊢
    □ kvAu1G γk (kvOpStep op) G Q := by
  iintro ⟨#Hinv, #HG⟩
  iapply cell_writeAu_core γk γc op G Q
  isplitl []
  · iexact Hinv
  iintro !> %σ %ids %ps %gs %d %HS Hids Ha HGσ
  imod HG $$ %σ %ids %ps %gs %d %HS Hids Ha HGσ with ⟨%ps', %gs', %d', %HS', Hids, Ha', HQ⟩
  imodintro
  iexists ps', gs', d'
  iframe Hids Ha' HQ
  ipureintro; exact ⟨HS', hop σ⟩

/-- Any lease can expire between client updates. The cell records this server-side revoke
without consuming the main thread's permission for an explicit revoke. -/
theorem cell_expiryAu (γk : KVNames) (γc : CellNames) :
    cellInv (GF := GF) γk γc ⊢ □ ∀ id, depositAU γk id := by
  iintro #Hinv !> %id
  ihave #Hau := cell_writeAu γk γc (.leaseRevoke id) (fun _ => expiryEvK γk id)
    (fun _ => iprop(True)) (etcd_auth.opOnce_revoke _) $$ []
  · isplitl []
    · iexact Hinv
    iintro !> %σ %ids %ps %gs %d %HS Hids Ha -
    imodintro
    iexists ps, gs, d
    iframe Hids Ha
    ipureintro; exact cellOk_expire HS id
  iunfold depositAU
  iexists (fun _ => iprop(True))
  iexact Hau


/-- The server gets only the persistent, expiry-guarded updates. -/
theorem cell_boot (γk : KVNames) (σ : KVState) (hx : mvcc.findKey xK σ.kvs = none) :
    etcdKV (GF := GF) γk σ ⊢ |={⊤}=> cellStart γk σ ∗ authExpiryCap true γk := by
  iintro Hσ
  imod cell_alloc γk σ hx $$ Hσ with Hinit
  iunfold cellStart at Hinit
  icases Hinit with ⟨%γc, %hp, #Hi, Hrest⟩
  ihave #He := cell_expiryAu γk γc $$ Hi
  imodintro
  isplitl [Hrest]
  · iunfold cellStart
    iexists γc
    iframe Hi Hrest
    ipureintro; exact hp
  iunfold authExpiryCap
  iintro !> - -
  iexact He

end defs
end etcd_authlease
end EtcdGrove
end Perennial
