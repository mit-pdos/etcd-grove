/-
**The server's lease requests in either auth mode** (auth-lease S3b, `notes/auth-lease-s3b-draft.md`
§2, §4.2, §4.3): what `EtcdServer.LeaseGrant`/`LeaseRevoke` need and give at the environment's auth
mode. Off (#90, the deposited-update design, ledger 2026-12-07), the client's update fired at the
commit and, for a grant at the revocable mode, the lease's deposited revocation (`depositAU`); on, the client's update fired at the commit (a KV write's, `kvAu1G … writeGrantG`,
F3 of the S3a Draft) and, on success, its result at the state the committed prefix before the entry
reached.

- `leaseGrantPermitM`, `leaseRevokePermitM`: the permits (on, the update; a grant's at whichever id
  the member fixes, `∀ id`), with their laws (`_false`, `_true`, `_mono`) and the proposal they make
  (`…_reqPropOk`, through `reqPropOkOn`'s write form, `reqPropOkM_true_writeL`).
- `leaseGrantResM`, `leaseRevokeResM`: the success's results (on, the header bound to the context,
  the entry committed after the prefix `L` with the auth state after it published, `pubAfterM`, and
  the client's result; a revocation's also granted there, `grantedAt`), with their laws.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem irrLeaseGrant_kind (id ttl : w64) : apply.dispatchKind (irrLeaseGrant id ttl) = .leaseGrant := by
  simp [apply.dispatchKind, irrLeaseGrant, apply.irrEmpty]

/-- **A revocable-mode grant's write grant tells its update the id is fresh** (auth-lease S4, the
thaw of 2026-11-18): no key had the lease `id` at any revision up to the state `σ` it fires at. -/
theorem writeGrantG_grant_fresh (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (id ttl : w64) (L₀ : List EntryModel) (σ : KVState) (hrev : γk.lm = .revocable) :
    writeGrantG (GF := GF) γk Gb (irrLeaseGrant id ttl) L₀ σ ⊢
      ⌜∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ id⌝ := by
  unfold writeGrantG
  iintro ⟨%hm, %L, -, -, -, %Hp⟩
  ipureintro
  refine Hp.2.2.2 id ?_
  unfold rqRevGrantId
  simp only [hrev, irrLeaseGrant_kind, and_self, ↓reduceIte]
  rfl

theorem irrLeaseRevoke_kind (id : w64) : apply.dispatchKind (irrLeaseRevoke id) = .leaseRevoke := by
  simp [apply.dispatchKind, irrLeaseRevoke, apply.irrEmpty]

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What `LeaseGrant` of TTL `ttl` needs, in the auth mode `on`**: its client's update at whichever id
the member fixes (`∀ id`: the generated id is not known to the caller); off (#90, the deposited-update
design, ledger 2026-12-07) with, in the revocable mode, the lease's deposited
revocation (`depositAU`), which the server fires when the lease expires; on, told its grant at the
caller's binding `Gb` and its lower bound `L₀` of the requested log (`writeGrantG`). -/
def leaseGrantPermitOn (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (ttl : w64) (Q : w64 → KVState → IProp GF) : IProp GF :=
  iprop(∀ id : w64, ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.leaseGrant id ttl)) (writeGrantG γk Gb (irrLeaseGrant id ttl) L₀) (Q id))

/-- (on: #92 7730059901) at some binding `G` the caller's `Gb` converts to (`grantConv`). -/
def leaseGrantPermitM (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (ttl : w64) (Q : w64 → KVState → IProp GF) : IProp GF :=
  match on with
  | false => iprop(∀ id : w64, kvAu1 γk (kvOpStep (.leaseGrant id ttl)) (Q id) ∗
      (⌜γk.lm = .revocable⌝ → depositAU γk id))
  | true => iprop(∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ leaseGrantPermitOn γ γk G ttl Q)

/-- **What `LeaseRevoke` of the lease `id` needs, in the auth mode `on`** (`leaseGrantPermitM`'s; off its
client's update, #90, ledger 2026-12-07). -/
def leaseRevokePermitOn (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (id : w64) (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.leaseRevoke id)) (writeGrantG γk Gb (irrLeaseRevoke id) L₀) Q)

/-- (on: #92 7730059901) at some binding `G` the caller's `Gb` converts to (`grantConv`). -/
def leaseRevokePermitM (on : Bool) (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (id : w64) (Q : KVState → IProp GF) : IProp GF :=
  match on with
  | false => kvAu1 γk (kvOpStep (.leaseRevoke id)) Q
  | true => iprop(∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗ leaseRevokePermitOn γ γk G id Q)

/-- **Lease `id`'s persistent deposit** (#90, ledger 2026-12-08, the guarded right): a client's update of the
revocation of `id`, persistent (a deposit is cut from it for every grant of `id`, `kvRevokeDep_depositAU`: grpc may
retry a grant), **told the expiry evidence** (`expiryEvK`) when it fires, its result the client's choice `Q` (the
server drops it). Firing it needs the evidence: the server revokes `id` through it only at an expiry revocation
whose evidence it holds, and the client's update, opened on the client's invariant, receives the evidence at the
commit (what lets a client keep "the lease is live, or its expiry evidence holds" in its invariant). -/
def kvRevokeDep (γk : KVNames) (id : w64) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF,
    □ kvAu1G γk (kvOpStep (.leaseRevoke id)) (fun _ => expiryEvK γk id) Q)

instance kvRevokeDep_persistent (γk : KVNames) (id : w64) : Persistent (kvRevokeDep (GF := GF) γk id) := by
  unfold kvRevokeDep; infer_instance

/-- **An auth-off client's right to grant leases** (#90, ledger 2026-12-08; revised the same day, the guarded
right): persistent updates of every grant, at no result, and, at the revocable mode only, every lease's persistent
deposit (`kvRevokeDep`: a revocation **told the expiry evidence**). What a client holding the KV half (in its
invariant) gives the off grant permit (`leaseGrantPermitM_false_of_right`: the grant's update and its lease's deposited
revocation, `kvRevokeDep_depositAU`); persistent, since grpc may retry a request. It holds no unguarded revocation: a
client's own `LeaseRevoke` carries its own per-request update (`leaseRevokePermitM false`,
`leaseRevokePermitM_false`). -/
def kvLeaseRight (γk : KVNames) : IProp GF :=
  iprop((∀ id : w64, ∀ ttl : w64, kvOpAu γk (.leaseGrant id ttl) (fun _ => iprop(True))) ∗
    □ (⌜γk.lm = .revocable⌝ → ∀ id : w64, kvRevokeDep γk id))

instance kvLeaseRight_persistent (γk : KVNames) : Persistent (kvLeaseRight (GF := GF) γk) := by
  unfold kvLeaseRight; infer_instance

omit raftAsm in
/-- **The lease right is the same at names `kvCongr` relates** (their state variable, lease mode, promises and
clock: a member's KV names and the view's). -/
theorem kvLeaseRight_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') :
    kvLeaseRight (GF := GF) γk = kvLeaseRight γk' := by
  obtain ⟨hst, hc0, hch, hlg, -, -, hrl, -, hlm, -, -, -, -, hlp, -, hclk⟩ := h
  simp only [kvLeaseRight, kvRevokeDep, kvOpAu, kvAu, kvAu1G, etcdKV, expiryEvK, validUntilK, validUntilUnderK,
    promiseWitK, kvClaim, kvLeases, kvFold, realTimeLbK, hst, hc0, hch, hlg, hrl, hlm, hlp, hclk]

omit raftAsm in
/-- **A persistent revocation update is a lease's persistent deposit** (told the evidence, which it ignores). -/
theorem kvOpAu_kvRevokeDep (γk : KVNames) (id : w64) (Q : KVState → IProp GF) :
    kvOpAu (GF := GF) γk (.leaseRevoke id) Q ⊢ kvRevokeDep γk id := by
  have h1 : kvOpAu (GF := GF) γk (.leaseRevoke id) Q ⊢
      kvAu1 γk (kvOpStep (.leaseRevoke id)) (fun σ => iprop(□ Q σ)) := by
    unfold kvOpAu kvAu kvAu1
    exact intuitionistically_elim
  have h2 : kvAu1 (GF := GF) γk (kvOpStep (.leaseRevoke id)) (fun σ => iprop(□ Q σ)) ⊢
      kvAu1G γk (kvOpStep (.leaseRevoke id)) (fun _ => expiryEvK γk id) (fun σ => iprop(□ Q σ)) := by
    unfold kvAu1 kvAu1G
    exact aupd_post_mono (fun _ _ => sep_mono_right sep_elim_left)
  unfold kvRevokeDep
  iintro #H
  iexists (fun σ => iprop(□ Q σ))
  imodintro
  iapply h2
  iapply h1
  iexact H

omit raftAsm in
/-- **A persistent deposit gives a grant's deposited revocation** (`depositAU`). -/
theorem kvRevokeDep_depositAU (γk : KVNames) (id : w64) :
    kvRevokeDep (GF := GF) γk id ⊢ depositAU γk id := by
  unfold kvRevokeDep depositAU
  iintro ⟨%Q, #H⟩
  iexists Q
  iexact H

/-- **A gRPC spec whose caller also hands in its lease right** (#90, ledger 2026-12-08): what an auth-off
`LeaseGrant` handler needs of its caller (the off permit, `leaseGrantPermitM_false_of_right`). -/
def leaseRightPre {Q R : Type} (γk : KVNames) (S : Q → (R → IProp GF) → IProp GF) :
    Q → (R → IProp GF) → IProp GF :=
  fun q Φ => iprop(kvLeaseRight γk ∗ S q Φ)

/-- The namespace of a client's invariant holding the right to step the store, about which it says nothing (`kvHalfInv`). -/
def kvHalfCN : Namespace := nroot .@ "kv_half_copy"

omit raftAsm in
theorem kvHalfCN_mask : (↑kvHalfCN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  Perennial.mask_ndot_ne2 nroot _ _ _ (by decide) (by decide)

/-- **The clients' KV half in an invariant** (#90, ledger 2026-12-08, step 3): what a workload of a granting cluster
does with the start's `etcdKV` (no workload reads the KV state there, the user's (C)), so that every client's update
fires on it (`kvOpAu_of_inv`), the lease right among them (`kvLeaseRight_of_inv`). It is the shared half (`kvHalfAt`,
#102 item 9) with the right to step it in an invariant too. -/
def kvHalfInv (γk : KVNames) : IProp GF :=
  iprop(∃ γs : GName, kvHalfAt γk γs ∗ inv kvHalfCN iprop(∃ σ : KVState, ghostVar γs (1 : Qp).half σ))

instance kvHalfInv_persistent (γk : KVNames) : Persistent (kvHalfInv (GF := GF) γk) := by
  unfold kvHalfInv; infer_instance

omit raftAsm in
/-- `kvHalfInv_alloc` over `GooseGlobalGS` (the dist start's instance). -/
theorem kvHalfInv_allocG (γk : KVNames) (σ : KVState) (E : CoPset) :
    etcdKV (GF := GF) γk σ ={E}=∗ kvHalfInv γk := by
  iintro Hk
  imod (kvHalfAt_alloc γk σ E) $$ Hk with ⟨%γs, #Hh, Hs⟩
  iunfold kvHalfInv
  imod inv_alloc kvHalfCN E iprop(∃ σ : KVState, ghostVar (GF := GF) γs (1 : Qp).half σ) $$ [Hs] with #Hi
  · inext
    iexists σ
    iexact Hs
  imodintro
  iexists γs
  iframe Hh Hi

omit raftAsm in
/-- **Every client update at no result fires on the clients' invariant.**
Never in a server-side proof: it gives any update, the unguarded revocation included, so only a workload's
own proof (which put its KV half in `kvHalfInv`) may use it (#90 review 7503765041, item 5). -/
theorem kvOpAu_of_inv (γk : KVNames) (op : KVOp) :
    kvHalfInv (GF := GF) γk ⊢ kvOpAu γk op (fun _ => iprop(True)) := by
  have Hm := kvHalfCN_mask
  iintro #Hinv
  unfold kvOpAu kvAu
  imodintro
  iunfold kvHalfInv at Hinv
  icases Hinv with ⟨%γs, #Hh, #Hinv⟩
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, Hs⟩
  imod (kvHalfAt_acc γk γs σ ((((⊤ : CoPset) \ ↑srvRaftN) \ ↑kvN) \ ↑kvHalfCN) (kvHalfN_mask_ne "kv_half_copy" (by decide))) $$ [$Hh $Hs] with ⟨Hσ, Hback⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hs
    imod Hclose $$ [Hs] with -
    · inext; iexists σ; iexact Hs
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    icases Hback with ⟨-, Hback⟩
    imod Hback $$ %op Hσ with Hs
    imod Hclose $$ [Hs] with -
    · inext; iexists _; iexact Hs
    imodintro
    imodintro
    itrivial

omit raftAsm in
/-- **The clients' invariant gives the lease right** (#90, step 3): its deposits ignore the evidence they are told
(a workload of a granting cluster keeps no lease fact in it). -/
theorem kvLeaseRight_of_inv (γk : KVNames) : kvHalfInv (GF := GF) γk ⊢ kvLeaseRight γk := by
  iintro #Hinv
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    iapply kvOpAu_of_inv
    iexact Hinv
  · iintro !> - %id
    iapply kvOpAu_kvRevokeDep _ _ (fun _ => iprop(True))
    iapply kvOpAu_of_inv
    iexact Hinv

omit raftAsm in
/-- **The clients' invariant is the same at names with the same state variable** (`kvSame`'s first conjunct: the
members of one cluster). -/
theorem kvHalfInv_st {γk γk' : KVNames} (h : γk.st = γk'.st) :
    kvHalfInv (GF := GF) γk = kvHalfInv γk' := by
  simp only [kvHalfInv, kvHalfAt, etcdKV, h]

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

omit raftAsm in
/-- Allocate the clients' KV-half invariant (`kvHalfInv`) from the start's `etcdKV` (stated over
`HeapGS`, the callers' instance, so their `imod` eliminates the update). -/
theorem kvHalfInv_alloc (γk : KVNames) (σ : KVState) (E : CoPset) :
    etcdKV (GF := GF) γk σ ={E}=∗ kvHalfInv γk := by
  iintro Hk
  imod (kvHalfAt_allocH γk σ E) $$ Hk with ⟨%γs, #Hh, Hs⟩
  iunfold kvHalfInv
  imod inv_alloc kvHalfCN E iprop(∃ σ : KVState, ghostVar (GF := GF) γs (1 : Qp).half σ) $$ [Hs] with #Hi
  · inext
    iexists σ
    iexact Hs
  imodintro
  iexists γs
  iframe Hh Hi


theorem leaseGrantPermitM_false (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (ttl : w64) (Q : w64 → KVState → IProp GF) :
    leaseGrantPermitM (GF := GF) false γ γk Gb ttl Q ⊣⊢ ∀ id : w64,
      kvAu1 γk (kvOpStep (.leaseGrant id ttl)) (Q id) ∗ (⌜γk.lm = .revocable⌝ → depositAU γk id) := by
  unfold leaseGrantPermitM; exact .rfl

theorem leaseRevokePermitM_false (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (id : w64) (Q : KVState → IProp GF) :
    leaseRevokePermitM (GF := GF) false γ γk Gb id Q ⊣⊢ kvAu1 γk (kvOpStep (.leaseRevoke id)) Q := by
  unfold leaseRevokePermitM; exact .rfl

/-- A persistent update fires once, its result persistent (`kvOpAu_one`). -/
theorem kvOpAu_kvAu1 (γk : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    kvOpAu (GF := GF) γk op Q ⊢ kvAu1 γk (kvOpStep op) (fun σ => iprop(□ Q σ)) :=
  kvOpAu_one γk op Q

/-- **A persistent revocation update is the lease's deposit** (`depositAU`, its evidence dropped). -/
theorem kvOpAu_depositAU (γk : KVNames) (id : w64) (Q : KVState → IProp GF) :
    kvOpAu (GF := GF) γk (.leaseRevoke id) Q ⊢ depositAU γk id := by
  unfold depositAU
  iintro H
  iexists (fun σ => iprop(□ Q σ))
  iapply kvAu1_G
  iapply kvOpAu_kvAu1 $$ H

/-- **The off grant permit, from the client's lease right** (at no result). -/
theorem leaseGrantPermitM_false_of_right (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (ttl : w64) :
    kvLeaseRight (GF := GF) γk ⊢ leaseGrantPermitM false γ γk Gb ttl (fun _ _ => iprop(□ True)) := by
  unfold kvLeaseRight
  iintro ⟨#Hg, #Hr⟩
  iapply (leaseGrantPermitM_false (GF := GF) γ γk Gb ttl (fun _ _ => iprop(□ True))).2
  iintro %id
  isplitl []
  · iapply kvOpAu_kvAu1
    iapply Hg
  · iintro %hm
    iapply kvRevokeDep_depositAU
    iapply Hr $$ %hm

theorem leaseGrantPermitM_true (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (ttl : w64) (Q : w64 → KVState → IProp GF) :
    leaseGrantPermitM (GF := GF) true γ γk Gb ttl Q ⊣⊢ ∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗
      ∀ id : w64, ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.leaseGrant id ttl)) (writeGrantG γk G (irrLeaseGrant id ttl) L₀) (Q id) :=
  .rfl

theorem leaseRevokePermitM_true (γ : ServerRaftNames) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (id : w64) (Q : KVState → IProp GF) :
    leaseRevokePermitM (GF := GF) true γ γk Gb id Q ⊣⊢ ∃ G : apply.HeaderModel → IProp GF, grantConv Gb G ∗
      ∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.leaseRevoke id)) (writeGrantG γk G (irrLeaseRevoke id) L₀) Q :=
  .rfl

/-- Today's on-permits are permits (`G := Gb`). -/
theorem leaseGrantPermitM_intro_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (ttl : w64) (Q : w64 → KVState → IProp GF) :
    leaseGrantPermitOn (GF := GF) γ γk Gb ttl Q ⊢ leaseGrantPermitM on γ γk Gb ttl Q := by
  subst hon
  unfold leaseGrantPermitM
  iintro H
  iexists Gb
  iframe H
  iapply grantConv_refl

theorem leaseRevokePermitM_intro_on (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (id : w64) (Q : KVState → IProp GF) :
    leaseRevokePermitOn (GF := GF) γ γk Gb id Q ⊢ leaseRevokePermitM on γ γk Gb id Q := by
  subst hon
  unfold leaseRevokePermitM
  iintro H
  iexists Gb
  iframe H
  iapply grantConv_refl

/-- **A lease permit under a conversion** (#92 7730059901). -/
theorem leaseGrantPermitM_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb G : apply.HeaderModel → IProp GF) (ttl : w64) (Q : w64 → KVState → IProp GF) :
    grantConv (GF := GF) Gb G ∗ leaseGrantPermitM on γ γk G ttl Q ⊢ leaseGrantPermitM on γ γk Gb ttl Q := by
  cases on
  · unfold leaseGrantPermitM; iintro ⟨-, H⟩; iexact H
  · unfold leaseGrantPermitM
    iintro ⟨#Hc, %G', #Hc', H⟩
    iexists G'
    iframe H
    iapply grantConv_trans Gb G G'
    iframe Hc Hc'

theorem leaseRevokePermitM_conv (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb G : apply.HeaderModel → IProp GF) (id : w64) (Q : KVState → IProp GF) :
    grantConv (GF := GF) Gb G ∗ leaseRevokePermitM on γ γk G id Q ⊢ leaseRevokePermitM on γ γk Gb id Q := by
  cases on
  · unfold leaseRevokePermitM; iintro ⟨-, H⟩; iexact H
  · unfold leaseRevokePermitM
    iintro ⟨#Hc, %G', #Hc', H⟩
    iexists G'
    iframe H
    iapply grantConv_trans Gb G G'
    iframe Hc Hc'

/-- A grant's permit made at a binding `Gb` serves a caller whose binding `Gb'` gives `Gb`. -/
theorem leaseGrantPermitM_mono (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (ttl : w64) (Q : w64 → KVState → IProp GF)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    leaseGrantPermitM (GF := GF) on γ γk Gb ttl Q ⊢ leaseGrantPermitM on γ γk Gb' ttl Q := by
  iintro H
  iapply leaseGrantPermitM_conv on γ γk Gb' Gb
  iframe H
  iapply grantConv_of_mono Gb' Gb hb

/-- `leaseGrantPermitM_mono` for a revocation. -/
theorem leaseRevokePermitM_mono (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (id : w64) (Q : KVState → IProp GF)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) :
    leaseRevokePermitM (GF := GF) on γ γk Gb id Q ⊢ leaseRevokePermitM on γ γk Gb' id Q := by
  iintro H
  iapply leaseRevokePermitM_conv on γ γk Gb' Gb
  iframe H
  iapply grantConv_of_mono Gb' Gb hb

open Iris.ProofMode in
/-- `leaseGrantPermitM_mono` under a persistent hypothesis `P` (O2's monotonicity laws, 2026-11-23). -/
theorem leaseGrantPermitM_mono_with (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (ttl : w64) (Q : w64 → KVState → IProp GF)
    (P : IProp GF) [Persistent P] (hb : ∀ hm, P ∗ Gb' hm ⊢ Gb hm) :
    P ∗ leaseGrantPermitM (GF := GF) on γ γk Gb ttl Q ⊢ leaseGrantPermitM on γ γk Gb' ttl Q := by
  iintro ⟨#HP, H⟩
  iapply leaseGrantPermitM_conv on γ γk Gb' Gb
  iframe H
  iapply grantConv_of_mono_with Gb' Gb P hb $$ HP

open Iris.ProofMode in
/-- `leaseRevokePermitM_mono` under a persistent hypothesis `P`. -/
theorem leaseRevokePermitM_mono_with (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (id : w64) (Q : KVState → IProp GF)
    (P : IProp GF) [Persistent P] (hb : ∀ hm, P ∗ Gb' hm ⊢ Gb hm) :
    P ∗ leaseRevokePermitM (GF := GF) on γ γk Gb id Q ⊢ leaseRevokePermitM on γ γk Gb' id Q := by
  iintro ⟨#HP, H⟩
  iapply leaseRevokePermitM_conv on γ γk Gb' Gb
  iframe H
  iapply grantConv_of_mono_with Gb' Gb P hb $$ HP

/-- **A grant's result in the mode `on`** at the header `hm` the server stamps and the committed
log `L` before its entry: `grantedRes` of the stamped request (never refused by the auth layer, `grantedAt_grant`), (#90 pg67) with
its commit output (`grantOutCap`: `grantOutK` unless capped, at the proposer's time bound `τ0` and token `γg`). -/
def grantQhOn (γl : GName) (γk : KVNames) (id ttl : w64) (γc γg : GName) (τ0 : Rat) (Q : w64 → KVState → IProp GF)
    (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(grantedRes γl γk (apply.withHeader (irrLeaseGrant id ttl) hm) γc (Q id) L₀ L ∗
    grantOutCap γk (apply.withHeader (irrLeaseGrant id ttl) hm) τ0 γg L)

/-- **A revocation's result in the mode `on`** (`grantQhOn`'s; its `grantOutCap` says nothing). -/
def revokeQhOn (γl : GName) (γk : KVNames) (id : w64) (γc : GName) (Q : KVState → IProp GF) (L₀ : List EntryModel)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(grantedRes γl γk (apply.withHeader (irrLeaseRevoke id) hm) γc Q L₀ L ∗
    grantOutCap γk (apply.withHeader (irrLeaseRevoke id) hm) 0 γc L)

/-- **A grant's update is its proposal in the mode `on`**, at the id the member fixed, with the
id's claim right (`grantIdOwn`, the off proposal's), (#90 pg67) and a revocable grant's time bound `τ0`. -/
theorem leaseGrantPermit_reqPropOk (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (id ttl : w64) (Q : w64 → KVState → IProp GF) (γc γg : GName)
    (τ0 : Rat) (hb : ∀ hm, Gb' hm ⊢ Gb hm) (hg : grantPropOk γk.lm (irrLeaseGrant id ttl)) :
    (∃ L₀ : List EntryModel, srvReqLogLb γ L₀ ∗
      kvAu1G γk (kvOpStep (.leaseGrant id ttl)) (writeGrantG γk Gb (irrLeaseGrant id ttl) L₀) (Q id)) ∗
      grantIdOwn γk (irrLeaseGrant id ttl) ∗
      (⌜rqRevGrantId γk.lm (irrLeaseGrant id ttl) ≠ none⌝ → realTimeLbK γk τ0) ⊢
      iprop(∃ L₀ : List EntryModel, reqPropOkM (GF := GF) true γ γk Gb' (irrLeaseGrant id ttl)
        (grantQhOn γ.raft.log γk id ttl γc γg τ0 Q L₀)) := by
  iintro ⟨⟨%L₀, #HL₀, Hau⟩, Hgo, #Hrt⟩
  ihave Hau := kvAu1G_mono γk _ _ (writeGrantG γk Gb' (irrLeaseGrant id ttl) L₀) (Q id)
    (fun σ => writeGrantG_mono γk Gb Gb' _ L₀ σ hb) $$ Hau
  have hk := irrLeaseGrant_kind id ttl
  have hop : reqKVOp (irrLeaseGrant id ttl) = some (.leaseGrant id ttl) := by
    unfold reqKVOp; rw [hk]; rfl
  have hq : grantQhOn (GF := GF) γ.raft.log γk id ttl γc γg τ0 Q L₀ =
      fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader (irrLeaseGrant id ttl) hm) γc (Q id) L₀ L ∗
        grantOutCap γk (apply.withHeader (irrLeaseGrant id ttl) hm) τ0 γg L) := rfl
  iexists L₀
  rw [hq]
  iapply reqPropOkM_true_writeL γ γk Gb' (irrLeaseGrant id ttl) (.leaseGrant id ttl) (Q id) γc γg τ0 L₀
    (Or.inr (Or.inl hg)) hop (rqShape_grant _ _ hg) rfl $$ [$Hrt $HL₀ $Hau $Hgo]

/-- **A revocation's permit is its proposal in the mode `on`.** -/
theorem leaseRevokePermit_reqPropOk (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (id : w64) (Q : KVState → IProp GF) (γc : GName)
    (hb : ∀ hm, Gb' hm ⊢ Gb hm) (hr : revokePropOk γk.lm (irrLeaseRevoke id)) :
    leaseRevokePermitM (GF := GF) true γ γk Gb id Q ⊢
      iprop(∃ L₀ : List EntryModel, reqPropOkMC true γ γk Gb' (irrLeaseRevoke id) (revokeQhOn γ.raft.log γk id γc Q L₀)) := by
  unfold leaseRevokePermitM leaseRevokePermitOn
  iintro ⟨%G, #Hc, %L₀, #HL₀, Hau⟩
  iexists L₀
  iapply reqPropOkMC_of_conv _ γ γk Gb' G
  isplitr
  · iapply grantConv_pre Gb' Gb G hb $$ Hc
  have hk := irrLeaseRevoke_kind id
  have hop : reqKVOp (irrLeaseRevoke id) = some (.leaseRevoke id) := by
    unfold reqKVOp; rw [hk]; rfl
  have hq : revokeQhOn (GF := GF) γ.raft.log γk id γc Q L₀ =
      fun hm L => iprop(grantedRes γ.raft.log γk (apply.withHeader (irrLeaseRevoke id) hm) γc Q L₀ L ∗
        grantOutCap γk (apply.withHeader (irrLeaseRevoke id) hm) 0 γc L) := rfl
  rw [hq]
  ihave Hgo := grantIdOwn_nonGrant (GF := GF) γk (irrLeaseRevoke id) (by rw [hk]; decide)
  ihave #Hrt := rtLbImpl_of_kind (GF := GF) γk (irrLeaseRevoke id) 0 (by rw [hk]; decide)
  iapply reqPropOkM_true_writeL γ γk G (irrLeaseRevoke id) (.leaseRevoke id) Q γc γc 0 L₀
    (Or.inr (Or.inr hr)) hop (rqShape_revoke _ _ hr) rfl $$ [$Hrt $HL₀ $Hau $Hgo]

/-- **A grant's success, in the auth mode `on`**: off (#90, ledger 2026-12-07) the
response's lease `id` and the client's result `Q id` at the state of a committed prefix `L` before the
grant's entry; on, for the lease `id` the response names (`ID`), the header `hm` the server stamped bound to the context, the grant of `id` stamped with
`hm` committed right after the prefix `L` with the auth state after it published (`pubAfterM`), and
the client's result `Q id` at the state of `L`. -/
def leaseGrantResM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (ttl : w64) (resp : Loc) (Q : w64 → KVState → IProp GF) : IProp GF :=
  match on with
  | false => iprop(∃ (id : w64) (L : List EntryModel),
      structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗ Q id (kvModelSt ρ.kv L))
  | true => iprop(∃ (id : w64) (hm : apply.HeaderModel) (L : List EntryModel),
      structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗
      hdrBoundM true s E tok hm ∗
      pubAfterM true E ρ (apply.withHeader (irrLeaseGrant id ttl) hm) L ∗
      Q id (kvStateOf (kvModel ρ.kv L) (kvLeases ρ.kv L)))

/-- **A revocation's success, in the auth mode `on`** (`leaseGrantResM`'s, and on the revocation granted
at `L`, `grantedAt`: the auth layer let it through; off the client's result at a prefix `L`, #90). -/
def leaseRevokeResM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (id : w64) (Q : KVState → IProp GF) : IProp GF :=
  match on with
  | false => iprop(∃ L : List EntryModel, Q (kvModelSt ρ.kv L))
  | true => iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
      hdrBoundM true s E tok hm ∗
      ⌜grantedAt ρ.kv (apply.withHeader (irrLeaseRevoke id) hm) L ∧ id ∈ (kvLeases ρ.kv L).ids⌝ ∗
      pubAfterM true E ρ (apply.withHeader (irrLeaseRevoke id) hm) L ∗
      Q (kvStateOf (kvModel ρ.kv L) (kvLeases ρ.kv L)))

theorem leaseGrantResM_false (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (ttl : w64) (resp : Loc) (Q : w64 → KVState → IProp GF) :
    leaseGrantResM (GF := GF) false s E ρ tok ttl resp Q ⊣⊢ ∃ (id : w64) (L : List EntryModel),
      structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗ Q id (kvModelSt ρ.kv L) := .rfl

theorem leaseRevokeResM_false (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (id : w64) (Q : KVState → IProp GF) :
    leaseRevokeResM (GF := GF) false s E ρ tok id Q ⊣⊢ ∃ L : List EntryModel, Q (kvModelSt ρ.kv L) := .rfl

theorem leaseGrantResM_true (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (ttl : w64) (resp : Loc) (Q : w64 → KVState → IProp GF) :
    leaseGrantResM (GF := GF) true s E ρ tok ttl resp Q ⊣⊢
      ∃ (id : w64) (hm : apply.HeaderModel) (L : List EntryModel),
        structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗
        hdrBoundM true s E tok hm ∗
        pubAfterM true E ρ (apply.withHeader (irrLeaseGrant id ttl) hm) L ∗
        Q id (kvStateOf (kvModel ρ.kv L) (kvLeases ρ.kv L)) := .rfl

theorem leaseRevokeResM_true (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (id : w64) (Q : KVState → IProp GF) :
    leaseRevokeResM (GF := GF) true s E ρ tok id Q ⊣⊢
      ∃ (hm : apply.HeaderModel) (L : List EntryModel),
        hdrBoundM true s E tok hm ∗
        ⌜grantedAt ρ.kv (apply.withHeader (irrLeaseRevoke id) hm) L ∧ id ∈ (kvLeases ρ.kv L).ids⌝ ∗
        pubAfterM true E ρ (apply.withHeader (irrLeaseRevoke id) hm) L ∗
        Q (kvStateOf (kvModel ρ.kv L) (kvLeases ρ.kv L)) := .rfl

/-- **The server's grant response at the lease `id`** (`leaseGrantedResp` with its `ID` named). -/
def leaseGrantedRespAt (E : apply.AEnv GF) (resp : Loc) (reqTTL id : w64) : IProp GF :=
  iprop(∃ (ttl : w64) (e : GoString) (i : Nat) (h : Loc) (rv : w64),
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" resp ↦□ h ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv ∗ ⌜rv ≠ W64 0⌝ ∗
    srvRevLb E (sint.Z rv) ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" resp) ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗ ⌜id ≠ W64 0⌝ ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" resp ↦□ ttl ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" resp ↦□ e ∗
    pbMsg etcdserverpb.ResponseHeader h [] ∗ pbMsg etcdserverpb.LeaseGrantResponse resp [] ∗
    ∃ l : Loc, lease.leaseLiveFrom (mvcc.api.mvccLeases E.γ) i id l ∗ lease.leaseReqIs (mvcc.api.mvccLeases E.γ) id reqTTL)

theorem leaseGrantedResp_iff_at (E : apply.AEnv GF) (resp : Loc) (reqTTL : w64) :
    leaseGrantedResp (GF := GF) E resp reqTTL ⊣⊢ ∃ id : w64, leaseGrantedRespAt E resp reqTTL id := by
  unfold leaseGrantedResp leaseGrantedRespAt
  constructor
  · iintro ⟨%id, %ttl, %e, %i, %h, %rv, H⟩
    iexists id, ttl, e, i, h, rv; iexact H
  · iintro ⟨%id, %ttl, %e, %i, %h, %rv, H⟩
    iexists id, ttl, e, i, h, rv; iexact H

/-- **The response's lease is the update's** (review r2 S1'): a grant's success at auth on names one
id, the response's `ID`, for which the lessor's history has the lease and the client's update fired. -/
theorem leaseGrantResM_true_id (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (ttl : w64) (resp : Loc) (Q : w64 → KVState → IProp GF) :
    leaseGrantedResp E resp ttl ∗ leaseGrantResM (GF := GF) true s E ρ tok ttl resp Q ⊢
      ∃ (id : w64) (hm : apply.HeaderModel) (L : List EntryModel), leaseGrantedRespAt E resp ttl id ∗
        hdrBoundM true s E tok hm ∗
        pubAfterM true E ρ (apply.withHeader (irrLeaseGrant id ttl) hm) L ∗
        Q id (kvStateOf (kvModel ρ.kv L) (kvLeases ρ.kv L)) := by
  unfold leaseGrantResM
  iintro ⟨Hr, ⟨%id, %hm, %L, #Hid, #Hb, #Hp, HQ⟩⟩
  ihave ⟨%id', Hr⟩ := (leaseGrantedResp_iff_at E resp ttl).1 $$ Hr
  iunfold leaseGrantedRespAt at Hr
  icases Hr with ⟨%t, %e, %i, %h, %rv, #Hh, #Hrv, %Hrv0, #Hlb, Hown, #Hid', %Hid0, #Ht, #He, #Hhpb, #Hrpb, %l, #Hl, #Hq⟩
  icombine Hid Hid' gives %Heq
  subst Heq
  iexists id, hm, L
  iframe Hb Hp HQ
  iunfold leaseGrantedRespAt
  iexists t, e, i, h, rv
  iframe Hh Hrv Hlb Hown Hid Ht He Hhpb Hrpb
  isplitr
  · ipureintro; exact Hrv0
  isplitr
  · ipureintro; exact Hid0
  iexists l; iframe Hl Hq

end defs

end EtcdGrove
end Perennial
