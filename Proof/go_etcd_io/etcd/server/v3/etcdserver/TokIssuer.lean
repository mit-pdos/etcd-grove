/- Record the committed entry before giving the provider the right to issue a token. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.auth.RootIssuer

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The provider uses the consistent index immediately preceding this entry. -/
def tokOrigin (r : ServerRaftNames) (t u : GoString) : IProp GF :=
  iprop(∃ (L : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
      (am : apply.AuthenticateModel) (x : w64), srvRLogLb r (L ++ [m]) ∗
      ⌜m.typ = W32 0 ∧ m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧
        rq.authenticate = some am ∧ uint.Z x + 1 = uint.Z m.index ∧ 1 ≤ uint.Z x ∧
        t = auth.simpleTok am.simpleToken x ∧ u = am.name⌝)

instance (r : ServerRaftNames) (t u : GoString) : Persistent (tokOrigin (GF := GF) r t u) := by
  unfold tokOrigin; infer_instance
instance (r : ServerRaftNames) (t u : GoString) : Timeless (tokOrigin (GF := GF) r t u) := by
  unfold tokOrigin; infer_instance

def tokIssuerN : Namespace := nroot .@ "tok_cmt"

/-- The provider can issue internal root tokens at index zero. Every other
issued token is backed by a committed Authenticate entry. -/
def tokRecord (r : ServerRaftNames) (γp : GName) (t u : GoString) : IProp GF :=
  iprop(tokOrigin r t u ∨ ∃ pre : GoString,
    ⌜t = auth.simpleTok pre (W64 0) ∧ u = go!"root"⌝ ∗ ghostMapElem γp pre DFrac.discard ())

instance (r : ServerRaftNames) (γp : GName) (t u : GoString) :
    Persistent (tokRecord (GF := GF) r γp t u) := by unfold tokRecord; infer_instance
instance (r : ServerRaftNames) (γp : GName) (t u : GoString) :
    Timeless (tokRecord (GF := GF) r γp t u) := by unfold tokRecord; infer_instance

/-- The apply thread owns half of the next-index bound. Root issuance
preserves the bound and needs no rights from the apply thread. -/
def tokIssuerBody (r : ServerRaftNames) (g δ γp : GName) : IProp GF :=
  iprop(∃ (F : GMap GoString GoString) (n : Int), ghostMapAuth g 1 F ∗
    ghostVar δ (1 : Qp).half n ∗
    ⌜∀ t, F.lookup t ≠ none → ∃ (pre : GoString) (i : w64),
      t = auth.simpleTok pre i ∧ (i = W64 0 ∨ uint.Z i < n)⌝ ∗
    □ ∀ (t u : GoString), ⌜F.lookup t = some u⌝ -∗ tokRecord r γp t u)

def tokRegistry (r : ServerRaftNames) (g : GName) : IProp GF :=
  iprop(∃ δ γp : GName, inv tokIssuerN (tokIssuerBody r g δ γp))

instance (r : ServerRaftNames) (g : GName) : Persistent (tokRegistry (GF := GF) r g) := by
  unfold tokRegistry; infer_instance

def tokIssuer (r : ServerRaftNames) (g : GName) (n : Int) : IProp GF :=
  iprop(auth.freshBelow g n ∨ ∃ δ γp : GName, inv tokIssuerN (tokIssuerBody r g δ γp) ∗
    ghostVar δ (1 : Qp).half n)

theorem tokOrigin_pos (r : ServerRaftNames) (u pre : GoString) (x : w64) :
    tokOrigin (GF := GF) r (auth.simpleTok pre x) u ⊢ ⌜1 ≤ uint.Z x⌝ := by
  unfold tokOrigin
  iintro ⟨%L, %m, %rq, %am, %y, -, %h⟩
  obtain ⟨-, -, -, -, -, hy, he, -⟩ := h
  have := auth.simpleTok_idx_inj _ _ _ _ he
  subst y; ipureintro; exact hy

theorem tokRoot_insert (r : ServerRaftNames) (g δ γp : GName) :
    inv tokIssuerN (tokIssuerBody (GF := GF) r g δ γp) ⊢ auth.rootIssuer g γp := by
  unfold tokIssuerBody auth.rootIssuer auth.prefix.fresh
  iintro #Hi !> %pre Hpre
  iinv Hi with ⟨%F, %n, >Ha, >Hn, >%hf, #Hrel⟩ Hcl
  imod Hrel with #Hrel
  cases hk : F.lookup (auth.simpleTok pre (W64 0)) with
  | some u =>
    ihave #Hrec := Hrel $$ %(auth.simpleTok pre (W64 0)) %u %hk
    iunfold tokRecord at Hrec
    icases Hrec with (#Ho | ⟨%p, %he, #Hp⟩)
    · ihave %hp := tokOrigin_pos r u pre (W64 0) $$ Ho
      have : uint.Z (W64 0) = 0 := by word
      omega
    · have h : pre = p := by
        have ht := he.1
        unfold auth.simpleTok at ht
        exact List.append_cancel_right (List.append_cancel_right ht)
      subst p
      ihave %hne := ghostMapElem_frac_ne γp pre pre DFrac.discard (DFrac.own 1)
        () () auth.discard_own_one_invalid $$ Hp Hpre
      exact (hne rfl).elim
  | none =>
    let t := auth.simpleTok pre (W64 0)
    imod ghost_map_insert t go!"root" hk $$ Ha with ⟨Ha, Ht⟩
    imod (ghostMapElem_persist pre γp (DFrac.own 1) ()) $$ Hpre with #Hp
    imod Hcl $$ [Ha Hn] with -
    · inext; iexists F.insert t go!"root", n; iframe Ha Hn
      isplitl []
      · ipureintro; intro k hm
        by_cases he : k = t
        · exact ⟨pre, W64 0, he, Or.inl rfl⟩
        · exact hf k (by simpa [GMap.insert, Ne.symm he] using hm)
      iintro !> %k %u %hu
      by_cases he : k = t
      · subst k
        have hu' : u = go!"root" := by simpa [GMap.insert] using hu.symm
        subst u
        iunfold tokRecord; iright; iexists pre; iframe Hp
        ipureintro; exact ⟨rfl, rfl⟩
      iapply Hrel $$ %k %u
      ipureintro; simpa [GMap.insert, Ne.symm he] using hu
    imodintro; iexact Ht

theorem tokIssuer_install_at (r : ServerRaftNames) (g γp : GName) (E : CoPset) :
    ghostMapAuth (GF := GF) g 1 (∅ : GMap GoString GoString) ⊢
      |={E}=> tokIssuer r g 0 ∗ tokRegistry r g ∗ auth.rootIssuer g γp := by
  iintro Ha
  imod ghostVar_alloc (GF := GF) (0 : Int) with ⟨%δ, Hn⟩
  icases (ghostVar_split_half δ 1 (0 : Int)).1 $$ Hn with ⟨Hn, Hn'⟩
  imod inv_alloc tokIssuerN E (tokIssuerBody r g δ γp) $$ [Ha Hn] with #Hi
  · inext; iunfold tokIssuerBody; iexists ∅, (0 : Int); iframe Ha Hn
    isplitl []
    · ipureintro; simp
    iintro !> %t %u %h; simp at h
  imodintro
  isplitl [Hn']
  · iunfold tokIssuer; iright; iexists δ, γp; iframe Hi Hn'
  isplitl []
  · iunfold tokRegistry; iexists δ, γp; iexact Hi
  iapply tokRoot_insert r g δ γp $$ Hi

theorem tokIssuer_install (r : ServerRaftNames) (g : GName) (E : CoPset) :
    ghostMapAuth (GF := GF) g 1 (∅ : GMap GoString GoString) ⊢
      |={E}=> tokIssuer r g 0 ∗ tokRegistry r g := by
  iintro Ha
  imod tokIssuer_install_at r g g E $$ Ha with ⟨Htok, #Hreg, -⟩
  imodintro; iframe Htok Hreg

theorem tokRegistry_lookup (r : ServerRaftNames) (γa : auth.AuthNames) (t u : GoString)
    (E : CoPset) (hE : (↑tokIssuerN : CoPset) ⊆ E) (ht : auth.tokIdxPos t) :
    tokRegistry (GF := GF) r γa.tok ∗ auth.tokIssued γa t u ⊢ |={E}=> tokOrigin r t u := by
  unfold tokRegistry tokIssuerBody auth.tokIssued
  iintro ⟨⟨%δ, %γp, #Hi⟩, #Ht, -⟩
  iinv Hi with ⟨%F, %n, >Ha, >Hn, >%hf, #Hrel⟩ Hcl
  icombine Ha Ht gives %hk
  imod Hcl $$ [Ha Hn] with -
  · inext; iexists F, n; iframe Ha Hn Hrel; ipureintro; exact hf
  imod Hrel with #Hrel
  imodintro
  ihave #Hrec := Hrel $$ %t %u %hk
  iunfold tokRecord at Hrec
  icases Hrec with (#Ho | ⟨%p, %he, -⟩)
  · iexact Ho
  · obtain ⟨pre, x, rfl, -, hx⟩ := ht
    have := auth.simpleTok_idx_inj _ _ _ _ he.1
    subst x; revert hx; word

theorem tokIssuer_mint (r : ServerRaftNames) (g : GName) (n : Int) (x : w64)
    (pre user : GoString) (hx : n ≤ uint.Z x) :
    tokIssuer (GF := GF) r g n ∗ tokOrigin r (auth.simpleTok pre x) user ⊢
      |={⊤}=> tokIssuer r g (uint.Z x + 1) ∗ ghostMapElem g (auth.simpleTok pre x) (DFrac.own 1) user := by
  unfold tokIssuer tokIssuerBody
  iintro ⟨(Hf | ⟨%δ, %γp, #Hi, Hn⟩), #Ho⟩
  · imod auth.freshBelow_mint g n x pre user hx $$ Hf with ⟨Hf, Ht⟩
    imodintro; iframe Ht; ileft; iexact Hf
  ihave %hx1 := tokOrigin_pos r user pre x $$ Ho
  iinv Hi with ⟨%F, %n', >Ha, >Hn', >%hf, #Hrel⟩ Hcl
  ihave %he := ghostVar_agree δ _ _ _ _ $$ Hn Hn'
  subst n'
  have hnone : F.lookup (auth.simpleTok pre x) = none := by
    apply Decidable.byContradiction
    intro h
    obtain ⟨p, i, heq, hi⟩ := hf _ h
    have := auth.simpleTok_idx_inj _ _ _ _ heq
    subst i
    rcases hi with hzero | hlt
    · subst x; revert hx1; word
    · omega
  imod ghost_map_insert (auth.simpleTok pre x) user hnone $$ Ha with ⟨Ha, Ht⟩
  imod ghostVar_update_halves (uint.Z x + 1) δ n n $$ Hn Hn' with ⟨Hn, Hn'⟩
  imod Hcl $$ [Ha Hn'] with -
  · inext; iexists F.insert (auth.simpleTok pre x) user, (uint.Z x + 1); iframe Ha Hn'
    isplitl []
    · ipureintro
      intro t ht
      by_cases h : t = auth.simpleTok pre x
      · exact ⟨pre, x, h, Or.inr (by omega)⟩
      obtain ⟨p, i, heq, hi⟩ := hf t (by simpa [GMap.insert, Ne.symm h] using ht)
      exact ⟨p, i, heq, hi.imp_right (by omega)⟩
    iintro !> %t %u %hk
    by_cases h : t = auth.simpleTok pre x
    · subst t
      have hu : u = user := by simpa [GMap.insert] using hk.symm
      subst u; iunfold tokRecord; ileft; iexact Ho
    · iapply Hrel $$ %t %u
      ipureintro; simpa [GMap.insert, Ne.symm h] using hk
  imodintro; iframe Ht; iright; iexists δ, γp; iframe Hi Hn

end EtcdGrove
end Perennial
