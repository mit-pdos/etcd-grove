/-
**The auth realization's per-backend invariant** (auth-schema-srv A6, 2026-11-18;
`notes/auth-schema-srv-handoff.md`, "A6 invariant, refined"). One invariant per backend `γc`, in the namespace
`authRealN` (disjoint from the backend's `rbClaimN` and from the store's `nroot.@"authRev"`), holding:
- **the buckets** (`bkCommon`, `bkIdle`): the claimed halves of the three auth buckets' readers' contents (`rbRd ½`), each a
  recorded state (`authStateAt`), the `auth` bucket the latest (`j_u, j_r ≤ j_a`), all no older than the
  realization's quarter of the published index; idle (the batch lock's share of the history, the claimed part,
  the batch token: every bucket at the history's last), in a batch (the write token deposited), or gone (after
  the retirement);
- **the life** (`realSt`): live (the publication share `liveP` (V-pub: the succession right waits in the store's
  vault, `pubVault`) and the retired token, the two reader pools and the rest of
  the open share), retired (the write token and the publication quarter, the pools), released (the write token,
  the whole currency, the retired token; the pools' remains).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSnapKit
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClaimedLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

/- The pin 3afd77e35's iris has its own `Pos.Countable Qp` (`instCountableQp`), which `AuthRealPool` (not
importing the file extension) resolves to; the file extension's `Fs.Qp.countable` (a duplicate, imported here
through the backend) would make this file's ghost maps over `Option Qp` (the pools' deposit receipts) a
different instance. -/
attribute [-instance] Perennial.Fs.Qp.countable

namespace Perennial
namespace EtcdGrove
namespace authReal

open Iris Iris.BI Iris.ProofMode backend

/-! ## The buckets' encodings -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- The auth buckets, as a list (the claim's `Sc`). -/
def authBktL : List GoString := [go!"auth", go!"authUsers", go!"authRoles"]

/-- **The `auth` bucket `ca` holds the state `st`'s flag and revision**: what `unsafeReadAuthEnabled` and
`unsafeReadAuthRevision` read of it, and a revision of 8 bytes if any. Unlike `schema.authBucketsAre`, true of
the boot buckets (empty: disabled, revision `0`). -/
def authAt (st : auth.AuthState) (ca : BktData) : Prop :=
  schema.enabledOf ⟨ca, ∅, ∅⟩ = st.enabled ∧ uint.nat (schema.revisionOf ⟨ca, ∅, ∅⟩) = st.revision ∧
    schema.revWf ca

/-- **The auth buckets `D` hold the view `v`**: each bucket its state's. -/
def viewAt (v : auth.BkView) (D : schema.AuthData) : Prop :=
  authAt v.atAuth D.auth ∧ (∃ dU, schema.usersAt v.atUsers D.users dU) ∧
    (∃ dR, schema.rolesAt v.atRoles D.roles dR)

theorem enabledOf_auth (D : schema.AuthData) : schema.enabledOf D = schema.enabledOf ⟨D.auth, ∅, ∅⟩ := rfl
theorem revisionOf_auth (D : schema.AuthData) : schema.revisionOf D = schema.revisionOf ⟨D.auth, ∅, ∅⟩ := rfl

theorem viewAt_wf {v : auth.BkView} {D : schema.AuthData} (h : viewAt v D) : schema.authWf D := by
  obtain ⟨⟨-, -, hr⟩, ⟨dU, hu⟩, ⟨dR, hrl⟩⟩ := h
  exact ⟨schema.usersDec_wf (schema.usersAt_dec hu), schema.rolesDec_wf (schema.rolesAt_dec hrl), hr⟩

end pure

/-! ## The ghost names -/

/-- **The realization's names of one backend**: the store's (`γa`), the backend's auth names (`γc`), the
tickets' (`γt`), the ticket pool's (`γm`, `γh`), the reserved pool's (`γm'`, `γh'`), the batch token's (`γk`), the
batch session's writes' (`γw`) and the store's publication vault's live token (`γv`, V-pub, shared by every backend of
the store). -/
structure RNames where
  γa : auth.AuthNames
  γc : auth.AuthBkNames
  γt : GName
  γm : GName
  γh : GName
  γm' : GName
  γh' : GName
  γk : GName
  γw : GName
  γv : GName

/-- The realization's invariants' namespace. -/
def authRealN : Namespace := nroot.@"authReal"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The reader slots' count of the ticket pool (one slot of the store's share is the reserved pool's). -/
def ticketN : Nat := authRdN - 1

/-- **What a reader of the ticket pool deposits** (its lent `L`): a share of the currency (the read contract's
first two clauses) or the write token (its third clause). -/
def depT (γ : RNames) : Option Qp → IProp GF
  | some q => auth.authCur γ.γc q
  | none => auth.authWTok γ.γc

/-- The three auth buckets' readers' contents, as a triple. -/
def csT (cs : GoString → BktData) : BktData × BktData × BktData :=
  (cs go!"auth", cs go!"authUsers", cs go!"authRoles")

/-- **The batch token's share** `q` at the auth buckets' readers' contents `x` (a ghost variable): the idle
branch holds it whole, a batch half (its lock token the other half: an untouched bucket's readers' contents are
the writer's), the gone branches whole at any contents. -/
def bkTok (γ : RNames) (q : Qp) (x : BktData × BktData × BktData) : IProp GF := ghostVar γ.γk q x

/-- A batch session's writes' kind, as a number (the session token's ghost variable). -/
def encW : auth.BkW → Nat
  | .idle => 0
  | .puts => 1
  | .dels => 2

theorem encW_inj : ∀ {a b : auth.BkW}, encW a = encW b → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [encW] at h)

/-- **The batch session token's share** `q` at the session's writes `w` (the write contract's `Sw w` is a half, the
lock token `Lk` the other half; the idle branch holds it whole between sessions). -/
def bkSw (γ : RNames) (q : Qp) (w : auth.AuthSess) : IProp GF := ghostVar γ.γw q (encW w.users, encW w.roles)

/-- **The batch token** (exclusive): the gone branches hold it. -/
def batchTok (γ : RNames) : IProp GF := iprop(∃ x, bkTok γ 1 x)

/-- **The buckets idle**: the lock's share of a history `hs` whose last is every bucket's state, at its last
index; the claimed part at contents `rc` that the readers see; the batch token at those contents; the session token whole; the rest `q0`
of the open share (a batch borrows it: `LockInsideApply` and `Commit` take a share). -/
def bkIdle (γ : RNames) (d : mvcc.KBReal) (q0 : Qp) (sa su sr : auth.AuthState) (ja ju jr : Nat)
    (cs : GoString → BktData) : IProp GF :=
  iprop(∃ (hs : List auth.AuthState) (rc : GMap GoString BktData) (w : auth.AuthSess), auth.authLockQ γ.γa hs ∗
    rbOwnInR d.γB (fun n => n ∈ authBktL) rc ∗ bkTok γ 1 (csT cs) ∗ bkSw γ 1 w ∗ bOpen d.γB q0 ∗
    ⌜hs.getLast? = some sa ∧ su = sa ∧ sr = sa ∧ ja = hs.length - 1 ∧ ju = ja ∧ jr = ja ∧
      ∀ n, n ∈ authBktL → bktOf rc n = cs n⌝)

/-- **The buckets' common part**: the readers' contents `cs` of the three buckets, their states `sa su sr`
recorded at `ja ju jr`, each no older than the published index `p` (whose quarter the live and retired branches
hold, V-pub). -/
def bkCommon (γ : RNames) (d : mvcc.KBReal) (cs : GoString → BktData) (sa su sr : auth.AuthState)
    (ja ju jr p : Nat) : IProp GF :=
  iprop(rbRd d.γB go!"auth" (1 : Qp).half (cs go!"auth") ∗
    rbRd d.γB go!"authUsers" (1 : Qp).half (cs go!"authUsers") ∗
    rbRd d.γB go!"authRoles" (1 : Qp).half (cs go!"authRoles") ∗
    auth.authStateAt γ.γa ja sa ∗ auth.authStateAt γ.γa ju su ∗ auth.authStateAt γ.γa jr sr ∗
    ⌜viewAt ⟨sa, su, sr⟩ ⟨cs go!"auth", cs go!"authUsers", cs go!"authRoles"⟩ ∧
      ju ≤ ja ∧ jr ≤ ja ∧ p ≤ ju ∧ p ≤ jr⌝)

/-- **The two reader pools** (`AuthRealPool`), each slot a reader slot of the backend with the share `s0` of
its open token: the ticket pool (`ticketN` slots, the tickets deposited, the readers' lent `depT`) and the
reserved pool (one slot, for the write token's reads: the write token deposited, nothing lent). -/
def pools (γ : RNames) (d : mvcc.KBReal) (s0 : Qp) : IProp GF :=
  iprop(poolSt γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) (rdTok d.γB d.P d.be) (bOpen d.γB s0) ticketN ∗
    poolSt γ.γm' γ.γh' (tokIn (auth.authWTok γ.γc)) (fun _ => iprop(True)) (rdTok d.γB d.P d.be)
      (bOpen d.γB s0) 1)

/-- **The pools after the release**: the held slots' receipts and tickets, the deposits' maps empty. -/
def poolsRel (γ : RNames) : IProp GF :=
  iprop(poolRel γ.γm γ.γh (ticketsIn γ.γt ticketN) ∗ poolRel γ.γm' γ.γh' (tokIn (auth.authWTok γ.γc)))

/-- **The buckets in a batch**: the write token deposited, half the batch token at the readers' contents. -/
def bkBatch (γ : RNames) (cs : GoString → BktData) : IProp GF :=
  iprop(auth.authWTok γ.γc ∗ bkTok γ (1 : Qp).half (csT cs))

/-- **The live realization's publication share** (V-pub, auth-schema-srv A6 (e), 2026-11-19, form decided by the
agent): its quarter of the published index's authority at `p` and the vault's live token. -/
def liveP (γ : RNames) (p : Nat) : IProp GF :=
  iprop(auth.authPubQ γ.γa (1 : Qp).half.half p ∗ token γ.γv)

/-- **The store's publication vault** (V-pub, 2026-11-19, form decided by the agent; questions.md "A6 (e) F-pub"):
the quarter of the published index's authority that the live backend's realization holds, with the live token, or,
while a backend is live, the succession right. A realization is created (boot, snapshot) with the succession right,
which it deposits, taking the quarter (the other side would make two succession rights); its retirement takes the
succession right back and deposits its quarter (the other side would make two live tokens). So the quarter passes
from each backend's realization to the next, where an old realization kept it until V-pub. The quarter comes with a
recorded state at an index `j ≥ p` (the history is longer than the published index: a new realization's buckets,
at the history's last state, are no older than it). -/
def pubVault (γa : auth.AuthNames) (γv : GName) : IProp GF :=
  iprop(((∃ (p j : Nat) (s : auth.AuthState), auth.authPubQ γa (1 : Qp).half.half p ∗ auth.authStateAt γa j s ∗
      ⌜p ≤ j⌝) ∗ token γv) ∨ auth.authSucc γa)

/-- The vault's namespace (disjoint from `authRealN`). -/
def pubVN : Namespace := nroot.@"authPubV"

/-- **The store's publication vault invariant.** -/
def vaultInv (γa : auth.AuthNames) (γv : GName) : IProp GF := iprop(inv pubVN (pubVault γa γv))

instance vaultInv_persistent (γa : auth.AuthNames) (γv : GName) : Persistent (vaultInv (GF := GF) γa γv) := by
  unfold vaultInv; infer_instance

/-- **The realization's state of one backend** (see the file header): the buckets' common part and the life:
live (the publication share `liveP` (V-pub; until then the succession right, now in the vault), the retired token, the pools; the buckets idle, with the rest `q0` of the open
share, or in a batch, the write token then deposited), retired (the apply thread's publication quarter, at `p`, the pools,
the rest of the open share; the buckets gone: the write token and the batch token kept) or released (the whole currency, the retired
token, the pools' remains; gone). -/
def realSt (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) : IProp GF :=
  iprop(∃ (cs : GoString → BktData) (sa su sr : auth.AuthState) (ja ju jr p : Nat),
    bkCommon γ d cs sa su sr ja ju jr p ∗
    ((liveP γ p ∗ auth.authRetired γ.γc ∗ pools γ d s0 ∗
        (bkIdle γ d q0 sa su sr ja ju jr cs ∨ bkBatch γ cs)) ∨
      (auth.authPubQ γ.γa (1 : Qp).half.half p ∗ pools γ d s0 ∗ bOpen d.γB q0 ∗ auth.authWTok γ.γc ∗ batchTok γ) ∨
      (auth.authCur γ.γc 1 ∗ auth.authRetired γ.γc ∗ poolsRel γ ∗ auth.authWTok γ.γc ∗ batchTok γ)))

/-- **The realization's invariant of one backend.** -/
def realInv (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) : IProp GF :=
  iprop(inv authRealN (realSt γ d s0 q0))

instance realInv_persistent (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) :
    Persistent (realInv (GF := GF) γ d s0 q0) := by
  unfold realInv; infer_instance

/-! ## The ticket pool's steps (the read contract's `Racq`, `Robs`, `Rrel`) -/

/-- **A ticket pool reader's receipt**: its deposit's entry, and the share lent the slot's. -/
def rcpt (γ : RNames) (s0 : Qp) (o : Option Qp) (qo : Qp) : IProp GF :=
  iprop(∃ k : Nat, ghostMapElem γ.γm k (DFrac.own 1) o ∗ ⌜qo = s0⌝)

theorem one_add_not_le (q : Qp) (h : (1 : Qp) + q ≤ 1) : False := by
  have h1 : (1 : Rat) + q.val ≤ 1 := h
  have := q.2
  grind

/-- A reader's deposit refutes the released backend (the whole currency and the write token). -/
theorem depT_released (γ : RNames) (o : Option Qp) :
    depT (GF := GF) γ o ∗ auth.authCur γ.γc 1 ∗ auth.authWTok γ.γc ⊢ False := by
  cases o with
  | some q =>
    simp only [depT, auth.authCur]
    iintro ⟨H1, H2, -⟩
    ihave %h := ghostVar_valid_2 _ _ _ _ _ $$ H2 H1
    exfalso; exact one_add_not_le q h.1
  | none =>
    simp only [depT, auth.authWTok]
    iintro ⟨H1, -, H2⟩
    iapply token_exclusive $$ H1 H2

/-- **`Racq`**: a ticket and the deposit for a reader slot, a share of the open token and the receipt. -/
theorem real_acq (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (o : Option Qp) :
    realInv (GF := GF) γ d s0 q0 ∗ ownToks γ.γt 1 ∗ depT γ o ∗ £ 1 ⊢
      |={⊤}=> ∃ qo : Qp, rdTok d.γB d.P d.be ∗ bOpen d.γB qo ∗ rcpt γ s0 o qo := by
  iintro ⟨#Hinv, Ht, Hd, Hlc⟩
  iunfold realInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ ∖ ↑authRealN) (P := realSt γ d s0 q0) $$ Hlc Hi with Hi
  iunfold realSt at Hi
  icases Hi with ⟨%cs, %sa, %su, %sr, %ja, %ju, %jr, %p, Hc, Hl⟩
  icases Hl with (⟨Hs, Hr, Hp, Hb⟩ | ⟨Hpt, Hp, Hq, HT, Hbt⟩ | ⟨Hcur, Hr, Hpr, HT, Hbt⟩)
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_acq _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ (ownToks γ.γt 1) ticketN
      (fun a => ticketsIn_dep γ.γt ticketN a) o $$ [$Hp1 $Ht $Hd] with ⟨Hp1, Htok, Hsh, %k, Hk⟩
    imod Hclose $$ [Hc Hs Hr Hp1 Hp2 Hb]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      ileft
      iframe Hs Hr Hb
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iexists s0
    iframe Htok Hsh
    iunfold rcpt
    iexists k
    iframe Hk
    ipureintro; rfl
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_acq _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ (ownToks γ.γt 1) ticketN
      (fun a => ticketsIn_dep γ.γt ticketN a) o $$ [$Hp1 $Ht $Hd] with ⟨Hp1, Htok, Hsh, %k, Hk⟩
    imod Hclose $$ [Hc Hpt Hp1 Hp2 Hq HT Hbt]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      iright; ileft
      iframe Hpt Hq HT Hbt
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iexists s0
    iframe Htok Hsh
    iunfold rcpt
    iexists k
    iframe Hk
    ipureintro; rfl
  · iexfalso
    iapply depT_released γ o $$ [$Hd $Hcur $HT]

/-- The readers' contents of the auth buckets are the buckets' common part's (the read lock held). -/
theorem bkCommon_rv (γ : RNames) (d : mvcc.KBReal) (cs : GoString → BktData) (sa su sr : auth.AuthState)
    (ja ju jr p : Nat) (x : Loc) (rv : RView) :
    bkCommon (GF := GF) γ d cs sa su sr ja ju jr p ∗ rtHeld d.γB d.P d.be x rv ⊢
      bkCommon γ d cs sa su sr ja ju jr p ∗ rtHeld d.γB d.P d.be x rv ∗
      ⌜schema.rvAuth d.P rv = ⟨cs go!"auth", cs go!"authUsers", cs go!"authRoles"⟩⌝ := by
  iintro ⟨Hc, Hh⟩
  iunfold bkCommon at Hc
  icases Hc with ⟨Ha, Hu, Hr, #Hsa, #Hsu, #Hsr, %Hv⟩
  rw [rtHeld_eq]
  icases rtHeldF_rbRd d.γB d.P d.be x rv _ go!"auth" _ _ $$ [$Hh $Ha] with ⟨Hh, Ha, %h1⟩
  icases rtHeldF_rbRd d.γB d.P d.be x rv _ go!"authUsers" _ _ $$ [$Hh $Hu] with ⟨Hh, Hu, %h2⟩
  icases rtHeldF_rbRd d.γB d.P d.be x rv _ go!"authRoles" _ _ $$ [$Hh $Hr] with ⟨Hh, Hr, %h3⟩
  iframe Hh
  isplitl [Ha Hu Hr]
  · iunfold bkCommon; iframe Ha Hu Hr; iframe #; ipureintro; exact Hv
  ipureintro
  unfold schema.rvAuth
  simp only [mvcc.authBI, mvcc.authUsersBI, mvcc.authRolesBI,
    go_etcd_io.etcd.server.v3.storage.schema.authName, go_etcd_io.etcd.server.v3.storage.schema.authUsersName,
    go_etcd_io.etcd.server.v3.storage.schema.authRolesName]
  rw [h1, h2, h3]

/-- The readers' contents of the auth buckets are the buckets' common part's (the read lock held), at the held read's names (#92 landing 1). -/
theorem bkCommon_rvN (γ : RNames) (d : mvcc.KBReal) (cs : GoString → BktData) (sa su sr : auth.AuthState)
    (ja ju jr p : Nat) (x : Loc) {nm : DBNames} (rv : RView) :
    bkCommon (GF := GF) γ d cs sa su sr ja ju jr p ∗ rtHeldN d.γB d.P d.be x nm rv ⊢
      bkCommon γ d cs sa su sr ja ju jr p ∗ rtHeldN d.γB d.P d.be x nm rv ∗
      ⌜schema.rvAuth d.P rv = ⟨cs go!"auth", cs go!"authUsers", cs go!"authRoles"⟩⌝ := by
  iintro ⟨Hc, Hh⟩
  iunfold bkCommon at Hc
  icases Hc with ⟨Ha, Hu, Hr, #Hsa, #Hsu, #Hsr, %Hv⟩
  rw [rtHeldN_eq]
  icases rtHeldFN_rbRd d.γB d.P d.be x rv _ go!"auth" _ _ $$ [$Hh $Ha] with ⟨Hh, Ha, %h1⟩
  icases rtHeldFN_rbRd d.γB d.P d.be x rv _ go!"authUsers" _ _ $$ [$Hh $Hu] with ⟨Hh, Hu, %h2⟩
  icases rtHeldFN_rbRd d.γB d.P d.be x rv _ go!"authRoles" _ _ $$ [$Hh $Hr] with ⟨Hh, Hr, %h3⟩
  iframe Hh
  isplitl [Ha Hu Hr]
  · iunfold bkCommon; iframe Ha Hu Hr; iframe #; ipureintro; exact Hv
  ipureintro
  unfold schema.rvAuth
  simp only [mvcc.authBI, mvcc.authUsersBI, mvcc.authRolesBI,
    go_etcd_io.etcd.server.v3.storage.schema.authName, go_etcd_io.etcd.server.v3.storage.schema.authUsersName,
    go_etcd_io.etcd.server.v3.storage.schema.authRolesName]
  rw [h1, h2, h3]

/-- **`Robs`**: with the read lock held, the receipt and the slot's share back for the deposit and a held
slot's receipt; the buckets read are well formed. -/
theorem real_obs (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (o : Option Qp) (x : Loc) (rv : RView) (qo : Qp) :
    realInv (GF := GF) γ d s0 q0 ∗ rtHeld d.γB d.P d.be x rv ∗ bOpen d.γB qo ∗ rcpt γ s0 o qo ∗ £ 1 ⊢
      |={⊤}=> rtHeld d.γB d.P d.be x rv ∗ depT γ o ∗ ownToks γ.γh 1 ∗ ⌜schema.authWf (schema.rvAuth d.P rv)⌝ := by
  iintro ⟨#Hinv, Hh, Ho, Hrc, Hlc⟩
  iunfold rcpt at Hrc
  icases Hrc with ⟨%k, Hk, %hq⟩
  subst hq
  iunfold realInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ ∖ ↑authRealN) (P := realSt γ d qo q0) $$ Hlc Hi with Hi
  iunfold realSt at Hi
  icases Hi with ⟨%cs, %sa, %su, %sr, %ja, %ju, %jr, %p, Hc, Hl⟩
  icases bkCommon_rv γ d cs sa su sr ja ju jr p x rv $$ [$Hc $Hh] with ⟨Hc, Hh, %Hrv⟩
  ihave %Hwf : ⌜schema.authWf (schema.rvAuth d.P rv)⌝ $$ [Hc]
  · iunfold bkCommon at Hc
    icases Hc with ⟨-, -, -, -, -, -, %Hv⟩
    ipureintro; rw [Hrv]; exact viewAt_wf Hv.1
  icases Hl with (⟨Hs, Hr, Hp, Hb⟩ | ⟨Hpt, Hp, Hq, HT, Hbt⟩ | ⟨Hcur, Hr, Hpr, HT, Hbt⟩)
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_obs _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ ticketN k o $$ [$Hp1 $Hk $Ho]
      with ⟨Hp1, Hd, Hy⟩
    imod Hclose $$ [Hc Hs Hr Hp1 Hp2 Hb]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      ileft
      iframe Hs Hr Hb
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iframe Hh Hd Hy
    ipureintro; exact Hwf
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_obs _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ ticketN k o $$ [$Hp1 $Hk $Ho]
      with ⟨Hp1, Hd, Hy⟩
    imod Hclose $$ [Hc Hpt Hp1 Hp2 Hq HT Hbt]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      iright; ileft
      iframe Hpt Hq HT Hbt
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iframe Hh Hd Hy
    ipureintro; exact Hwf
  · iunfold poolsRel at Hpr
    icases Hpr with ⟨Hpr1, -⟩
    iexfalso
    iapply poolRel_noRcpt γ.γm γ.γh (ticketsIn γ.γt ticketN) k o $$ [$Hpr1 $Hk]

/-- **`Rrel`**: the slot and the held slot's receipt back for a ticket (after the release, the slot is dropped). -/
theorem real_rel (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) :
    realInv (GF := GF) γ d s0 q0 ∗ rdTok d.γB d.P d.be ∗ ownToks γ.γh 1 ∗ £ 1 ⊢ |={⊤}=> ownToks γ.γt 1 := by
  iintro ⟨#Hinv, Htok, Hy, Hlc⟩
  iunfold realInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ ∖ ↑authRealN) (P := realSt γ d s0 q0) $$ Hlc Hi with Hi
  iunfold realSt at Hi
  icases Hi with ⟨%cs, %sa, %su, %sr, %ja, %ju, %jr, %p, Hc, Hl⟩
  icases Hl with (⟨Hs, Hr, Hp, Hb⟩ | ⟨Hpt, Hp, Hq, HT, Hbt⟩ | ⟨Hcur, Hr, Hpr, HT, Hbt⟩)
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_rel _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ (ownToks γ.γt 1) ticketN
      (fun a => ticketsIn_wd γ.γt ticketN a) $$ [$Hp1 $Hy $Htok] with ⟨Hp1, HR⟩
    imod Hclose $$ [Hc Hs Hr Hp1 Hp2 Hb]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      ileft
      iframe Hs Hr Hb
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iexact HR
  · iunfold pools at Hp
    icases Hp with ⟨Hp1, Hp2⟩
    imod pool_rel _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (depT γ) _ _ (ownToks γ.γt 1) ticketN
      (fun a => ticketsIn_wd γ.γt ticketN a) $$ [$Hp1 $Hy $Htok] with ⟨Hp1, HR⟩
    imod Hclose $$ [Hc Hpt Hp1 Hp2 Hq HT Hbt]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      iright; ileft
      iframe Hpt Hq HT Hbt
      iunfold pools
      iframe Hp1 Hp2
    imodintro
    iexact HR
  · iunfold poolsRel at Hpr
    icases Hpr with ⟨Hpr1, Hpr2⟩
    imod poolRel_rel _ γ.γm γ.γh (ticketsIn γ.γt ticketN) (ownToks γ.γt 1)
      (fun a => ticketsIn_wd γ.γt ticketN a) $$ [$Hpr1 $Hy] with ⟨Hpr1, HR⟩
    imod Hclose $$ [Hc Hcur Hr Hpr1 Hpr2 HT Hbt]
    · inext
      iunfold realSt
      iexists cs, sa, su, sr, ja, ju, jr, p
      iframe Hc
      iright; iright
      iframe Hcur Hr HT Hbt
      iunfold poolsRel
      iframe Hpr1 Hpr2
    imodintro
    iexact HR

/-! ## Real reads' views (after schema's `RLock`) -/

/-- **The view of a held read**: the buckets read hold a view of recorded states, each no older than any
published lower bound `i`, the `auth` bucket's the latest. The reader's lent share of the currency (`depT γ (some q)`)
refutes the released branch, which holds no quarter of the published index (V-pub). -/
theorem real_view (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (Y : RView → IProp GF) (x : schema.Sess)
    (D : schema.AuthData) (i : Nat) (q : Qp) :
    realInv (GF := GF) γ d s0 q0 ∗ schema.heldR d.γB d.P d.be Y x D ∗ auth.authPubLb γ.γa i ∗ depT γ (some q) ∗
      £ 1 ⊢
      |={⊤}=> schema.heldR d.γB d.P d.be Y x D ∗ depT γ (some q) ∗
        ∃ v : auth.BkView, ⌜viewAt v D⌝ ∗ auth.authViewSnapFrom (.on γ.γa) i v := by
  iintro ⟨#Hinv, Hh, #Hlb, Hd, Hlc⟩
  iunfold schema.heldR at Hh
  icases Hh with ⟨%rv, %Hrv, Hh, HY⟩
  iunfold realInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ ∖ ↑authRealN) (P := realSt γ d s0 q0) $$ Hlc Hi with Hi
  iunfold realSt at Hi
  icases Hi with ⟨%cs, %sa, %su, %sr, %ja, %ju, %jr, %p, Hc, Hl⟩
  icases bkCommon_rvN γ d cs sa su sr ja ju jr p x.1 rv $$ [$Hc $Hh] with ⟨Hc, Hh, %Hcs⟩
  iunfold bkCommon at Hc
  icases Hc with ⟨Ha, Hu, Hr, #Hsa, #Hsu, #Hsr, %Hv⟩
  iunfold auth.authPubLb at Hlb
  ihave %Hip : ⌜i ≤ p⌝ $$ [Hl Hd]
  · icases Hl with (⟨Hlp, -⟩ | ⟨Hp, -⟩ | ⟨Hcur, -, -, HT, -⟩)
    · iunfold liveP at Hlp
      icases Hlp with ⟨Hp, -⟩
      iunfold auth.authPubQ at Hp
      ihave %h := monoNatLbOwn_valid γ.γa.pub _ p i $$ Hp Hlb
      ipureintro; exact h.2
    · iunfold auth.authPubQ at Hp
      ihave %h := monoNatLbOwn_valid γ.γa.pub _ p i $$ Hp Hlb
      ipureintro; exact h.2
    · iexfalso
      iapply depT_released γ (some q) $$ [$Hd $Hcur $HT]
  imod Hclose $$ [Ha Hu Hr Hl]
  · inext
    iunfold realSt
    iexists cs, sa, su, sr, ja, ju, jr, p
    iframe Hl
    iunfold bkCommon
    iframe Ha Hu Hr; iframe #
    ipureintro; exact Hv
  imodintro
  iframe Hd
  isplitl [Hh HY]
  · iunfold schema.heldR
    iexists rv
    iframe Hh HY
    ipureintro; exact Hrv
  iexists ⟨sa, su, sr⟩
  isplitr
  · ipureintro
    rw [← Hrv.1, Hcs]
    exact Hv.1
  simp only [auth.authViewSnapFrom]
  iexists ja, ju, jr
  iframe #
  ipureintro
  obtain ⟨-, h1, h2, h3, h4⟩ := Hv
  exact ⟨by omega, by omega, h1, h2⟩

/-- **The view of a held read with the write token and the history's half**: no batch is open, so every
bucket is at the history's last state. -/
theorem real_viewIdle (γ : RNames) (d : mvcc.KBReal) (s0 q0 : Qp) (Y : RView → IProp GF) (x : schema.Sess)
    (D : schema.AuthData) (hs : List auth.AuthState) :
    realInv (GF := GF) γ d s0 q0 ∗ schema.heldR d.γB d.P d.be Y x D ∗ auth.authWTok γ.γc ∗
      auth.authHistHalf γ.γa hs ∗ £ 1 ⊢
      |={⊤}=> schema.heldR d.γB d.P d.be Y x D ∗ auth.authWTok γ.γc ∗ auth.authHistHalf γ.γa hs ∗
        ∃ st : auth.AuthState, ⌜viewAt (auth.BkView.uni st) D ∧ hs.getLast? = some st⌝ ∗
          auth.authSnap (.on γ.γa) st := by
  iintro ⟨#Hinv, Hh, HT, Hhh, Hlc⟩
  iunfold schema.heldR at Hh
  icases Hh with ⟨%rv, %Hrv, Hh, HY⟩
  iunfold realInv at Hinv
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ ∖ ↑authRealN) (P := realSt γ d s0 q0) $$ Hlc Hi with Hi
  iunfold realSt at Hi
  icases Hi with ⟨%cs, %sa, %su, %sr, %ja, %ju, %jr, %p, Hc, Hl⟩
  icases bkCommon_rvN γ d cs sa su sr ja ju jr p x.1 rv $$ [$Hc $Hh] with ⟨Hc, Hh, %Hcs⟩
  icases Hl with (⟨Hs, Hr, Hp, Hb⟩ | ⟨Hpt, Hp, Hq, HT', Hbt⟩ | ⟨Hcur, Hr, Hpr, HT', Hbt⟩)
  · icases Hb with (Hid | Hbb)
    · iunfold bkIdle at Hid
      icases Hid with ⟨%hs', %rc, %w, Hlq, Hro, Hbt, Hsw, Hq, %Hid⟩
      ihave %Heq := auth.authHistHalf_lockQ_agree γ.γa hs hs' $$ Hhh Hlq
      subst Heq
      obtain ⟨hl, hu, hr, -, -, -, -⟩ := id Hid
      iunfold bkCommon at Hc
      icases Hc with ⟨Ha, Hu, Hr', #Hsa, #Hsu, #Hsr, %Hv⟩
      imod Hclose $$ [Ha Hu Hr' Hs Hr Hp Hq Hlq Hro Hbt Hsw]
      · inext
        iunfold realSt
        iexists cs, sa, su, sr, ja, ju, jr, p
        isplitl [Ha Hu Hr']
        · iunfold bkCommon; iframe Ha Hu Hr'; iframe #; ipureintro; exact Hv
        ileft
        iframe Hs Hr Hp
        ileft
        iunfold bkIdle
        iexists hs, rc, w
        iframe Hlq Hro Hbt Hsw Hq
        ipureintro; exact Hid
      imodintro
      iframe HT Hhh
      isplitl [Hh HY]
      · iunfold schema.heldR; iexists rv; iframe Hh HY; ipureintro; exact Hrv
      iexists sa
      isplitr
      · ipureintro
        refine ⟨?_, hl⟩
        rw [← Hrv.1, Hcs]
        have h := Hv.1
        rw [hu, hr] at h
        exact h
      simp only [auth.authSnap]
      iexists ja
      iexact Hsa
    · iunfold bkBatch at Hbb
      icases Hbb with ⟨HT', -⟩
      iunfold auth.authWTok at HT HT'
      iexfalso
      iapply token_exclusive $$ HT HT'
  · iunfold auth.authWTok at HT HT'
    iexfalso
    iapply token_exclusive $$ HT HT'
  · iunfold auth.authWTok at HT HT'
    iexfalso
    iapply token_exclusive $$ HT HT'

/-! ## The users' walk at a state -/

/-- The walk's messages, each a user of the state (`userOutD_are` per entry). -/
theorem zip_userOut (st : auth.AuthState) (m : BktData) (dU : GoString → auth.UserRec)
    (h : schema.usersAt st m dU) :
    ∀ (us : List Loc) (es : List Ent), (∀ e ∈ es, m.lookup e.1 = some e.2) →
      ([∗list] x ∈ us.zip es, auth.ownUser (GF := GF) x.1 (dU x.2.1)) ⊢
        [∗list] x ∈ us.zip (es.map Prod.fst), auth.userOut x.1 st x.2
  | [], es, _ => by
    simp only [List.zip_nil_left]
    iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | u :: us, [], _ => by
    simp only [List.map_nil, List.zip_nil_right]
    iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | u :: us, e :: es, he => by
    simp only [List.zip_cons_cons, List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H1]
    · have hl : m.lookup e.1 = some e.2 := he e (List.mem_cons_self ..)
      iapply schema.userOutD_are st m u e.1 dU h
      unfold schema.userOutD
      rw [hl]
      iexact H1
    · iapply zip_userOut st m dU h us es (fun e' he' => he e' (List.mem_cons_of_mem _ he')) $$ H

/-- **The users' walk at a state** (`unsafeGetAllUsers` of a users bucket holding `st` with the records
`dU`): the state's users (`auth.usersOut`). -/
theorem usersOutD_at (st : auth.AuthState) (m : BktData) (dU : GoString → auth.UserRec) (s : GoSlice)
    (h : schema.usersAt st m dU) :
    schema.usersOutD (GF := GF) s m dU ⊢ auth.usersOut s st := by
  iintro H
  iunfold schema.usersOutD at H
  icases H with ⟨%us, %es, Hs, %Hp, Hl⟩
  have hmem : ∀ e ∈ es, m.lookup e.1 = some e.2 := fun e he =>
    (schema.mem_bktEnts_iff m e.1 e.2).1 (Hp.1.mem_iff.1 he)
  iunfold auth.usersOut
  iexists us, es.map Prod.fst
  iframe Hs
  isplitr
  · ipureintro
    refine ⟨by rw [List.length_map]; exact Hp.2, ?_, ?_⟩
    · exact (Hp.1.map Prod.fst).nodup_iff.2 (schema.sorted_keys_nodup (bktEnts_sorted m))
    · intro n
      rw [← h.1 n, List.mem_map]
      constructor
      · rintro ⟨e, he, rfl⟩; rw [hmem e he]; rfl
      · intro hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨(n, v), Hp.1.mem_iff.2 ((schema.mem_bktEnts_iff m n v).2 hv), rfl⟩
  iapply zip_userOut st m dU h us es hmem $$ Hl

end defs

end authReal
end EtcdGrove
end Perennial
