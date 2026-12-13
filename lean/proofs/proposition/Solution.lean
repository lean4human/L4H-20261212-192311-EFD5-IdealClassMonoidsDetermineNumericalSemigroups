import Target

open scoped Pointwise

/- The induction uses García-Sánchez, arXiv:2311.15265v2, Theorem 18.
   Covers in the idempotent order add exactly one gap. In the unique-cover
   case, the existence of a nonidentity ideal not fixed by the cover detects
   whether the largest gap has a midpoint. -/
namespace IdealMonoidRecovery

private abbrev Ideals := CasabellaIdealClasses.NormalizedIdeal
private abbrev combine := @CasabellaIdealClasses.add

private theorem stable {S : AddSubmonoid ℕ} (I : Ideals S) {a s : ℕ}
    (ha : a ∈ I.val) (hs : s ∈ S) : a + s ∈ I.val := by
  rw [← I.property.2]
  exact Set.add_mem_add ha hs

private theorem containsBase {S : AddSubmonoid ℕ} (I : Ideals S) :
    (S : Set ℕ) ⊆ I.val := by
  intro s hs
  simpa using stable I I.property.1 hs

private def ofOver {S T : AddSubmonoid ℕ} (h : S ≤ T) : Ideals S :=
  ⟨T, T.zero_mem, Set.Subset.antisymm
    (by
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact T.add_mem ha (h hb))
    (by
      intro x hx
      simpa using Set.add_mem_add hx S.zero_mem)⟩

private theorem leftSubset {S : AddSubmonoid ℕ} (I J : Ideals S) :
    I.val ⊆ (combine I J).val := by
  intro x hx
  change x ∈ I.val + J.val
  simpa using Set.add_mem_add hx J.property.1

private def asOver {S : AddSubmonoid ℕ} (I : Ideals S)
    (h : combine I I = I) : AddSubmonoid ℕ where
  carrier := I.val
  zero_mem' := I.property.1
  add_mem' := by
    intro a b ha hb
    have hab : a + b ∈ (combine I I).val := Set.add_mem_add ha hb
    simpa only [h] using hab

private theorem idem_ofOver {S T : AddSubmonoid ℕ} (h : S ≤ T) :
    combine (ofOver h) (ofOver h) = ofOver h := by
  apply Subtype.ext
  apply Set.Subset.antisymm _ (leftSubset _ _)
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact T.add_mem ha hb

private theorem idem_order {S : AddSubmonoid ℕ} {J : Ideals S}
    (hJ : combine J J = J) (I : Ideals S) :
    combine I J = J ↔ I.val ⊆ J.val := by
  constructor
  · intro h
    simpa only [h] using leftSubset I J
  · intro h
    apply Subtype.ext
    apply Set.Subset.antisymm _ (by
      intro x hx
      change x ∈ I.val + J.val
      simpa using Set.add_mem_add I.property.1 hx)
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact (asOver J hJ).add_mem (h ha) hb

private def restrictBase {S T : AddSubmonoid ℕ} (h : S ≤ T) (I : Ideals T) :
    Ideals S :=
  ⟨I.val, I.property.1, Set.Subset.antisymm
    (by
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact stable I ha (h hb))
    (by
      intro x hx
      simpa using Set.add_mem_add hx S.zero_mem)⟩

private def extendBase {S T : AddSubmonoid ℕ} (h : S ≤ T)
    (I : Ideals S) (hI : combine I (ofOver h) = I) : Ideals T :=
  ⟨I.val, I.property.1, congrArg Subtype.val hI⟩

private theorem restrict_fixed {S T : AddSubmonoid ℕ} (h : S ≤ T) (I : Ideals T) :
    combine (restrictBase h I) (ofOver h) = restrictBase h I :=
  Subtype.ext I.property.2

private def overEquiv {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J))
    {U : AddSubmonoid ℕ} (h : S ≤ U) :
    Ideals U ≃ Ideals (asOver (e (ofOver h)) (by rw [← he, idem_ofOver])) := by
  have hIdem : combine (e (ofOver h)) (e (ofOver h)) = e (ofOver h) := by
    rw [← he, idem_ofOver]
  let V := asOver (e (ofOver h)) hIdem
  have hV : T ≤ V := containsBase (e (ofOver h))
  have hVeq : ofOver hV = e (ofOver h) := Subtype.ext rfl
  change Ideals U ≃ Ideals V
  refine {
    toFun := fun I => extendBase hV (e (restrictBase h I)) (by
      rw [hVeq, ← he, restrict_fixed])
    invFun := fun J => extendBase h (e.symm (restrictBase hV J)) (by
      apply e.injective
      rw [he, e.apply_symm_apply, ← hVeq, restrict_fixed])
    left_inv := ?_
    right_inv := ?_ }
  · intro I
    apply Subtype.ext
    change (e.symm (e (restrictBase h I))).val = I.val
    rw [e.symm_apply_apply]
    rfl
  · intro J
    apply Subtype.ext
    change (e (e.symm (restrictBase hV J))).val = J.val
    rw [e.apply_symm_apply]
    rfl

private theorem overEquiv_combine {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J))
    {U : AddSubmonoid ℕ} (h : S ≤ U) (I J : Ideals U) :
    overEquiv e he h (combine I J) = combine (overEquiv e he h I) (overEquiv e he h J) := by
  have hRestrict : restrictBase h (combine I J) =
      combine (restrictBase h I) (restrictBase h J) := Subtype.ext rfl
  apply Subtype.ext
  change (e (restrictBase h (combine I J))).val =
    (combine (e (restrictBase h I)) (e (restrictBase h J))).val
  rw [hRestrict, he]

private theorem largestGap {S : AddSubmonoid ℕ} (hS : ((S : Set ℕ)ᶜ).Finite)
    (hne : S ≠ ⊤) : ∃ f, f ∉ S ∧ ∀ n, n ∉ S → n ≤ f := by
  classical
  have hnonempty : hS.toFinset.Nonempty := by
    by_contra h
    apply hne
    apply top_unique
    intro n _
    by_contra hn
    exact h ⟨n, hS.mem_toFinset.mpr hn⟩
  exact ⟨_, hS.mem_toFinset.mp (Finset.max'_mem _ hnonempty),
    fun n hn => Finset.le_max' _ n (hS.mem_toFinset.mpr hn)⟩

private def fillLargest {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) ∪ {f}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    have hfpos : 0 < f := Nat.pos_of_ne_zero (fun h => hf (h ▸ S.zero_mem))
    have hlarge : ∀ n, f < n → n ∈ S := by
      intro n h
      by_contra hn
      exact (Nat.not_lt_of_ge (hmax n hn)) h
    intro a b ha hb
    change (a ∈ S ∨ a = f) at ha
    change (b ∈ S ∨ b = f) at hb
    change a + b ∈ S ∨ a + b = f
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact Or.inl (S.add_mem ha hb)
      · by_cases ha0 : a = 0
        · exact Or.inr (by simp [ha0])
        · exact Or.inl (hlarge _ (by omega))
    · by_cases hb0 : b = 0
      · exact Or.inr (by simp [hb0])
      · exact Or.inl (hlarge _ (by omega))

private def imageOver {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J))
    {U : AddSubmonoid ℕ} (h : S ≤ U) : AddSubmonoid ℕ :=
  asOver (e (ofOver h)) (by rw [← he, idem_ofOver])

private theorem imageOver_base {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) :
    imageOver e he (le_refl S) = T := by
  apply le_antisymm (α := AddSubmonoid ℕ) _ (containsBase (e (ofOver (le_refl S))))
  change (e (ofOver (le_refl S))).val ⊆ (T : Set ℕ)
  apply (idem_order (idem_ofOver (le_refl T)) _).mp
  have hId : combine (ofOver (le_refl S)) (e.symm (ofOver (le_refl T))) =
      e.symm (ofOver (le_refl T)) := by
    apply Subtype.ext
    change (S : Set ℕ) + (e.symm (ofOver (le_refl T))).val =
      (e.symm (ofOver (le_refl T))).val
    rw [add_comm, (e.symm (ofOver (le_refl T))).property.2]
  simpa only [he, e.apply_symm_apply] using congrArg e hId

private theorem imageOver_le_iff {S T U V : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) (hU : S ≤ U) (hV : S ≤ V) :
    imageOver e he hU ≤ imageOver e he hV ↔ U ≤ V := by
  have hIdem : combine (e (ofOver hV)) (e (ofOver hV)) = e (ofOver hV) := by
    rw [← he, idem_ofOver]
  change (e (ofOver hU)).val ⊆ (e (ofOver hV)).val ↔
    (ofOver hU).val ⊆ (ofOver hV).val
  rw [← idem_order hIdem, ← idem_order (idem_ofOver hV), ← he]
  exact e.injective.eq_iff

private theorem imageOver_lt_iff {S T U V : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) (hU : S ≤ U) (hV : S ≤ V) :
    imageOver e he hU < imageOver e he hV ↔ U < V := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, imageOver_le_iff, imageOver_le_iff]

private def SingleStep (S U : AddSubmonoid ℕ) : Prop :=
  S < U ∧ ∀ V : AddSubmonoid ℕ, S < V → V ≤ U → V = U

private theorem imageOver_surjective {S T V : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) (hV : T ≤ V) :
    ∃ (U : AddSubmonoid ℕ) (hU : S ≤ U), imageOver e he hU = V := by
  have hIdem : combine (e.symm (ofOver hV)) (e.symm (ofOver hV)) = e.symm (ofOver hV) := by
    apply e.injective
    rw [he, e.apply_symm_apply, idem_ofOver]
  let U := asOver (e.symm (ofOver hV)) hIdem
  have hU : S ≤ U := containsBase (e.symm (ofOver hV))
  refine ⟨U, hU, ?_⟩
  have hEq : ofOver hU = e.symm (ofOver hV) := Subtype.ext rfl
  ext n
  change n ∈ (e (ofOver hU)).val ↔ n ∈ V
  rw [hEq, e.apply_symm_apply]
  rfl

private theorem imageOver_singleStep {S T U : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) (h : SingleStep S U) :
    SingleStep T (imageOver e he h.1.le) := by
  have baseEq := imageOver_base e he
  constructor
  · exact (congrArg (fun W : AddSubmonoid ℕ => W < imageOver e he h.1.le) baseEq).mp
      ((imageOver_lt_iff e he (le_refl S) h.1.le).mpr h.1)
  · intro V hTV hVU
    obtain ⟨V', hSV', rfl⟩ := imageOver_surjective e he hTV.le
    have hBetween : imageOver e he (le_refl S) < imageOver e he hSV' := baseEq.symm ▸ hTV
    have hV' := h.2 _ ((imageOver_lt_iff e he _ _).mp hBetween)
      ((imageOver_le_iff e he _ _).mp hVU)
    subst V'
    rfl

private theorem step_has_one_gap {S U : AddSubmonoid ℕ} (h : SingleStep S U)
    (hS : ((S : Set ℕ)ᶜ).Finite) :
    ∃ f ∈ U, f ∉ S ∧ (U : Set ℕ) = (S : Set ℕ) ∪ {f} := by
  classical
  have hDiff : ((U : Set ℕ) \ (S : Set ℕ)).Finite := hS.subset fun _ hx => hx.2
  have hNon : hDiff.toFinset.Nonempty := by
    by_contra hEmpty
    apply h.1.not_ge
    intro n hn
    by_contra hnS
    exact hEmpty ⟨n, hDiff.mem_toFinset.mpr ⟨hn, hnS⟩⟩
  let f := hDiff.toFinset.max' hNon
  have hf : f ∈ U ∧ f ∉ S := hDiff.mem_toFinset.mp (Finset.max'_mem _ hNon)
  have hlarge : ∀ n ∈ U, f < n → n ∈ S := by
    intro n hn hfn
    by_contra hnS
    exact (not_lt_of_ge (Finset.le_max' _ n (hDiff.mem_toFinset.mpr ⟨hn, hnS⟩))) hfn
  let V : AddSubmonoid ℕ := {
    carrier := (S : Set ℕ) ∪ {f}
    zero_mem' := Or.inl S.zero_mem
    add_mem' := by
      have hfpos : 0 < f := Nat.pos_of_ne_zero (fun hz => hf.2 (hz ▸ S.zero_mem))
      intro a b ha hb
      change a ∈ S ∨ a = f at ha
      change b ∈ S ∨ b = f at hb
      change a + b ∈ S ∨ a + b = f
      rcases ha with ha | rfl
      · rcases hb with hb | rfl
        · exact Or.inl (S.add_mem ha hb)
        · by_cases ha0 : a = 0
          · exact Or.inr (by simp [ha0])
          · exact Or.inl (hlarge _ (U.add_mem (h.1.le ha) hf.1) (by omega))
      · by_cases hb0 : b = 0
        · exact Or.inr (by simp [hb0])
        · have hbU : b ∈ U := hb.elim (fun hbS => h.1.le hbS) (fun he => he.symm ▸ hf.1)
          exact Or.inl (hlarge _ (U.add_mem hf.1 hbU) (by omega)) }
  have hSV : S < V := lt_of_le_not_ge (fun _ hn => Or.inl hn)
    (fun hVS => hf.2 (hVS (show f ∈ V from Or.inr rfl)))
  have hVU : V ≤ U := fun _ hn => hn.elim (fun hnS => h.1.le hnS) (fun he => he.symm ▸ hf.1)
  have he := h.2 V hSV hVU
  exact ⟨f, hf.1, hf.2, by rw [← he]; rfl⟩

private theorem fillLargest_step {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f) : SingleStep S (fillLargest hf hmax) := by
  constructor
  · exact lt_of_le_not_ge (fun _ hn => Or.inl hn)
      (fun h => hf (h (show f ∈ fillLargest hf hmax from Or.inr rfl)))
  · intro V hSV hV
    have hfV : f ∈ V := by
      by_contra hfV
      apply hSV.not_ge
      intro x hx
      have hx' : x ∈ S ∨ x = f := hV hx
      exact hx'.elim id (fun he => (hfV (he ▸ hx)).elim)
    exact le_antisymm hV (fun _ hx => hx.elim (fun hn => hSV.le hn) (fun he => he.symm ▸ hfV))

private theorem gapCard_step {S U : AddSubmonoid ℕ} (h : SingleStep S U)
    (hS : ((S : Set ℕ)ᶜ).Finite) (hU : ((U : Set ℕ)ᶜ).Finite) :
    hS.toFinset.card = hU.toFinset.card + 1 := by
  classical
  obtain ⟨f, hfU, hfS, he⟩ := step_has_one_gap h hS
  have hInsert : hS.toFinset = insert f hU.toFinset := by
    ext n
    simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff, Finset.mem_insert]
    change n ∉ S ↔ n = f ∨ n ∉ (U : Set ℕ)
    rw [he]
    by_cases hn : n = f
    · subst n
      simp [hfS]
    · simp [hn]
  rw [hInsert, Finset.card_insert_of_notMem]
  simpa using hfU

private theorem top_of_equiv {T : AddSubmonoid ℕ} (e : Ideals ⊤ ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) : T = ⊤ := by
  obtain ⟨V, hV, hEq⟩ := imageOver_surjective e he (show T ≤ ⊤ from le_top)
  have hV' : V = ⊤ := top_unique hV
  subst V
  exact (imageOver_base e he).symm.trans hEq

private theorem step_image_eq {S T U : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) (h : SingleStep S U)
    (hS : ((S : Set ℕ)ᶜ).Finite) (hT : ((T : Set ℕ)ᶜ).Finite)
    (recover : ∀ {V W : AddSubmonoid ℕ} (hV : ((V : Set ℕ)ᶜ).Finite)
      (_hW : ((W : Set ℕ)ᶜ).Finite), hV.toFinset.card < hS.toFinset.card →
      (∃ f : Ideals V ≃ Ideals W, ∀ I J, f (combine I J) = combine (f I) (f J)) →
      V = W) : imageOver e he h.1.le = U := by
  let V := imageOver e he h.1.le
  have hU : ((U : Set ℕ)ᶜ).Finite := hS.subset (Set.compl_subset_compl.mpr h.1.le)
  have hV : ((V : Set ℕ)ᶜ).Finite :=
    hT.subset (Set.compl_subset_compl.mpr (containsBase (e (ofOver h.1.le))))
  have hCard := gapCard_step h hS hU
  have hEq : U = V := recover hU hV (by omega)
    ⟨overEquiv e he h.1.le, overEquiv_combine e he h.1.le⟩
  exact hEq.symm

private theorem step_of_special {S : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∉ S) (hDouble : x + x ∈ S)
    (hAdd : ∀ s ∈ S, 0 < s → x + s ∈ S) :
    ∃ U : AddSubmonoid ℕ, SingleStep S U ∧ (U : Set ℕ) = (S : Set ℕ) ∪ {x} := by
  let U : AddSubmonoid ℕ := {
    carrier := (S : Set ℕ) ∪ {x}
    zero_mem' := Or.inl S.zero_mem
    add_mem' := by
      intro a b ha hb
      change a ∈ S ∨ a = x at ha
      change b ∈ S ∨ b = x at hb
      change a + b ∈ S ∨ a + b = x
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact Or.inl (S.add_mem ha hb)
      · by_cases hz : a = 0
        · exact Or.inr (by simp [hz])
        · exact Or.inl (by simpa only [Nat.add_comm] using hAdd a ha (Nat.pos_of_ne_zero hz))
      · by_cases hz : b = 0
        · exact Or.inr (by simp [hz])
        · exact Or.inl (hAdd b hb (Nat.pos_of_ne_zero hz))
      · exact Or.inl hDouble }
  refine ⟨U, ⟨lt_of_le_not_ge (fun _ hn => Or.inl hn) ?_, ?_⟩, rfl⟩
  · intro he
    exact hx (he (show x ∈ U from Or.inr rfl))
  · intro V hV hVU
    have hxV : x ∈ V := by
      by_contra hn
      apply hV.not_ge
      intro n hnv
      have hnU : n ∈ S ∨ n = x := hVU hnv
      exact hnU.elim id (fun he => (hn (he ▸ hnv)).elim)
    exact le_antisymm hVU (fun _ hn => hn.elim (fun hs => hV.le hs) (fun he => he.symm ▸ hxV))

private theorem gap_reflect {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f)
    (hUnique : ∀ U, SingleStep S U → U = fillLargest hf hmax) :
    ∀ x, x ∉ S → x + x ≠ f → f - x ∈ S := by
  classical
  by_contra! h
  obtain ⟨n, hn, hnMid, hnOther⟩ := h
  let candidates := (Finset.range (f + 1)).filter
    (fun x => f < x + x ∧ x ∉ S ∧ f - x ∉ S)
  have hnLe := hmax n hn
  have hNe : candidates.Nonempty := by
    by_cases hnUpper : f < n + n
    · exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnUpper, hn, hnOther⟩⟩
    · exact ⟨f - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, hnOther, by simpa only [show f - (f - n) = n by omega] using hn⟩⟩
  let x := candidates.max' hNe
  obtain ⟨hxBound, hxUpper, hx, hxOther⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hNe)
  have hxLe : x ≤ f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxBound)
  have hxDouble : x + x ∈ S := by
    by_contra hg
    exact (not_lt_of_ge (hmax _ hg)) hxUpper
  have hxAdd : ∀ s ∈ S, 0 < s → x + s ∈ S := by
    intro s hs hspos
    by_contra hgap
    have hle := hmax _ hgap
    have hOther : f - (x + s) ∉ S := by
      intro hS
      have hsum := S.add_mem hS hs
      rw [show f - (x + s) + s = f - x by omega] at hsum
      exact hxOther hsum
    have hmem : x + s ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hgap, hOther⟩
    have hleMax : x + s ≤ x := Finset.le_max' _ _ hmem
    omega
  obtain ⟨U, hU, he⟩ := step_of_special hx hxDouble hxAdd
  have hxU : x ∈ U := by
    change x ∈ (U : Set ℕ)
    rw [he]
    exact Or.inr rfl
  rw [hUnique U hU] at hxU
  have hxEq : x ∈ S ∨ x = f := hxU
  have hxf := hxEq.resolve_left hx
  exact hxOther (Nat.sub_eq_zero_of_le hxf.ge ▸ S.zero_mem)

private def principalOver {S : AddSubmonoid ℕ} (x : ℕ) : Ideals S :=
  ⟨{n | n ∈ S ∨ ∃ s ∈ S, n = x + s}, Or.inl S.zero_mem, Set.Subset.antisymm
    (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases ha with haS | ⟨c, hc, rfl⟩
      · exact Or.inl (S.add_mem haS hb)
      · exact Or.inr ⟨c + b, S.add_mem hc hb, Nat.add_assoc _ _ _⟩)
    (by
      intro n hn
      simpa using Set.add_mem_add hn S.zero_mem)⟩

private theorem baseEquiv {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, e (combine I J) = combine (e I) (e J)) :
    e (ofOver (le_refl S)) = ofOver (le_refl T) := by
  apply Subtype.ext
  exact congrArg (fun U : AddSubmonoid ℕ => (U : Set ℕ)) (imageOver_base e he)

private theorem midpoint_iff {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f)
    (hUnique : ∀ U, SingleStep S U → U = fillLargest hf hmax) :
    (∃ n, n + n = f) ↔
      ∃ I : Ideals S, I ≠ ofOver (le_refl S) ∧
        combine I (ofOver (fillLargest_step hf hmax).1.le) ≠ I := by
  have hfpos : 0 < f := Nat.pos_of_ne_zero (fun hz => hf (hz ▸ S.zero_mem))
  have hFill : S ≤ fillLargest hf hmax := (fillLargest_step hf hmax).1.le
  have fixed_iff (I : Ideals S) : combine I (ofOver hFill) = I ↔ f ∈ I.val := by
    constructor
    · intro h
      have hTwo : 0 + f ∈ (combine I (ofOver hFill)).val :=
        Set.add_mem_add I.property.1 (show f ∈ fillLargest hf hmax from Or.inr rfl)
      simpa [h] using hTwo
    · intro hfI
      apply Subtype.ext
      apply Set.Subset.antisymm _ (leftSubset _ _)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hb' : b ∈ S ∨ b = f := hb
      rcases hb' with hbS | rfl
      · exact stable I ha hbS
      · by_cases ha0 : a = 0
        · simpa [ha0] using hfI
        · apply containsBase I
          by_contra hgap
          have hBound := hmax _ hgap
          change a + b ≤ b at hBound
          omega
  constructor
  · rintro ⟨x, hx⟩
    have hxS : x ∉ S := fun h => hf (hx ▸ S.add_mem h h)
    refine ⟨principalOver x, ?_, ?_⟩
    · intro he
      have hMem : x ∈ (principalOver (S := S) x).val :=
        Or.inr ⟨0, S.zero_mem, (Nat.add_zero _).symm⟩
      rw [he] at hMem
      exact hxS hMem
    · intro h
      rcases (fixed_iff _).mp h with hgap | ⟨s, hs, hsum⟩
      · exact hf hgap
      · have hxs : x = s := by omega
        exact hxS (hxs.symm ▸ hs)
  · rintro ⟨I, hI, hFixed⟩
    have hfI : f ∉ I.val := fun hm => hFixed ((fixed_iff I).mpr hm)
    have hex : ∃ x ∈ I.val, x ∉ S := by
      by_contra! h
      exact hI (Subtype.ext (Set.Subset.antisymm h (containsBase I)))
    obtain ⟨x, hxI, hxS⟩ := hex
    refine ⟨x, ?_⟩
    by_contra hx
    have hsub : f - x ∈ S := gap_reflect hf hmax hUnique x hxS hx
    have hsum := stable I hxI hsub
    exact hfI (by simpa only [show x + (f - x) = f by have := hmax x hxS; omega] using hsum)

private theorem gap_count {S : AddSubmonoid ℕ} (hS : ((S : Set ℕ)ᶜ).Finite)
    {f : ℕ} (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f)
    (hUnique : ∀ U, SingleStep S U → U = fillLargest hf hmax) :
    hS.toFinset.card = (f + 1) / 2 + (if f % 2 = 0 then 1 else 0) := by
  classical
  let low := Finset.range ((f + 1) / 2)
  let pick (x : ℕ) := if x ∈ S then f - x else x
  have pick_gap {x : ℕ} (hx : x ∈ low) : pick x ∉ S := by
    have hx' : x < (f + 1) / 2 := Finset.mem_range.mp hx
    unfold pick
    split
    · intro hg
      have hs := S.add_mem ‹x ∈ S› hg
      exact hf (by rwa [show x + (f - x) = f by omega] at hs)
    · assumption
  have pick_pair {x : ℕ} : pick x = x ∨ pick x = f - x := by
    unfold pick
    split <;> simp
  have pick_inj : Set.InjOn pick low := by
    intro x hx y hy hxy
    have hx' : x < (f + 1) / 2 := Finset.mem_range.mp hx
    have hy' : y < (f + 1) / 2 := Finset.mem_range.mp hy
    rcases pick_pair (x := x) with h1 | h1 <;>
      rcases pick_pair (x := y) with h2 | h2 <;> rw [h1, h2] at hxy <;> omega
  have pick_surj {x : ℕ} (hx : x ∉ S) (hxmid : x + x ≠ f) : x ∈ low.image pick := by
    have hxle := hmax x hx
    have hFlip := gap_reflect hf hmax hUnique x hx hxmid
    apply Finset.mem_image.mpr
    by_cases hLower : x + x < f
    · exact ⟨x, Finset.mem_range.mpr (by omega), by simp [pick, hx]⟩
    · refine ⟨f - x, Finset.mem_range.mpr (by omega), ?_⟩
      simp [pick, hFlip, show f - (f - x) = x by omega]
  have hCard : (low.image pick).card = (f + 1) / 2 := by
    rw [Finset.card_image_of_injOn pick_inj, Finset.card_range]
  split_ifs with hEven
  · have hMid : f / 2 + f / 2 = f := by omega
    have hGap : f / 2 ∉ S := fun hs => hf (hMid ▸ S.add_mem hs hs)
    have hEq : hS.toFinset = insert (f / 2) (low.image pick) := by
      ext x
      rw [hS.mem_toFinset, Finset.mem_insert]
      change x ∉ S ↔ _
      constructor
      · intro hx
        by_cases he : x + x = f
        · exact Or.inl (by omega)
        · exact Or.inr (pick_surj hx he)
      · rintro (rfl | hx)
        · exact hGap
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact pick_gap hy
    rw [hEq, Finset.card_insert_of_notMem, hCard]
    intro hm
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
    have hx' : x < (f + 1) / 2 := Finset.mem_range.mp hx
    rcases pick_pair (x := x) with h | h <;> rw [h] at he <;> omega
  · have hEq : hS.toFinset = low.image pick := by
      ext x
      rw [hS.mem_toFinset]
      change x ∉ S ↔ _
      constructor
      · intro hx
        exact pick_surj hx (by omega)
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact pick_gap hy
    simpa only [hEq, Nat.add_zero] using hCard

private theorem intersect_steps {S U V : AddSubmonoid ℕ} (hU : SingleStep S U)
    (hV : SingleStep S V) (hne : U ≠ V) (hS : ((S : Set ℕ)ᶜ).Finite) :
    U ⊓ V = S := by
  obtain ⟨a, _, _, ha⟩ := step_has_one_gap hU hS
  obtain ⟨b, _, _, hb⟩ := step_has_one_gap hV hS
  have hab : a ≠ b := by
    intro he
    apply hne
    apply SetLike.coe_injective
    rw [ha, hb, he]
  apply le_antisymm _ (le_inf hU.1.le hV.1.le)
  intro n hn
  have hna : n ∈ (U : Set ℕ) := hn.1
  have hnb : n ∈ (V : Set ℕ) := hn.2
  rw [ha] at hna
  rw [hb] at hnb
  by_contra hns
  exact hab ((hna.resolve_left hns).symm.trans (hnb.resolve_left hns))

private theorem fill_remove {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hmax : ∀ n, n ∉ S → n ≤ f) :
    (S : Set ℕ) = (fillLargest hf hmax : Set ℕ) \ {f} := by
  ext n
  change n ∈ S ↔ (n ∈ S ∨ n = f) ∧ n ≠ f
  exact ⟨fun hn => ⟨Or.inl hn, fun he => hf (he ▸ hn)⟩,
    fun hn => hn.1.resolve_right hn.2⟩

private theorem recover {S : AddSubmonoid ℕ} (hS : ((S : Set ℕ)ᶜ).Finite) :
    ∀ {T : AddSubmonoid ℕ}, ((T : Set ℕ)ᶜ).Finite →
      (∃ e : Ideals S ≃ Ideals T, ∀ I J, e (combine I J) = combine (e I) (e J)) →
      S = T := by
  classical
  induction hRank : hS.toFinset.card using Nat.strong_induction_on generalizing S with
  | h rank ih =>
    intro T hT ⟨e, he⟩
    have eInv : ∀ I J, e.symm (combine I J) = combine (e.symm I) (e.symm J) := by
      intro I J
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply]
    by_cases hStop : S = ⊤
    · subst S
      exact (top_of_equiv e he).symm
    have htStop : T ≠ ⊤ := by
      intro h
      subst T
      exact hStop (top_of_equiv e.symm eInv)
    have recoverSmall : ∀ {V W : AddSubmonoid ℕ} (hV : ((V : Set ℕ)ᶜ).Finite)
        (_hW : ((W : Set ℕ)ᶜ).Finite), hV.toFinset.card < hS.toFinset.card →
        (∃ f : Ideals V ≃ Ideals W, ∀ I J, f (combine I J) = combine (f I) (f J)) →
        V = W := by
      intro V W hV hW hLess hEquiv
      exact ih _ (hRank ▸ hLess) hV rfl hW hEquiv
    have common (U : AddSubmonoid ℕ) (hU : SingleStep S U) : SingleStep T U := by
      have hImage := step_image_eq e he hU hS hT recoverSmall
      exact hImage ▸ imageOver_singleStep e he hU
    have commonBack (U : AddSubmonoid ℕ) (hU : SingleStep T U) : SingleStep S U := by
      obtain ⟨V, hV, hImage⟩ := imageOver_surjective e he hU.1.le
      have hStep : SingleStep S V := by
        refine ⟨?_, ?_⟩
        · apply (imageOver_lt_iff e he (le_refl S) hV).mp
          rw [imageOver_base, hImage]
          exact hU.1
        · intro W hWS hWV
          have hWT : T < imageOver e he hWS.le :=
            (congrArg (fun Z : AddSubmonoid ℕ => Z < imageOver e he hWS.le)
              (imageOver_base e he)).mp ((imageOver_lt_iff e he (le_refl S) hWS.le).mpr hWS)
          have hWU : imageOver e he hWS.le ≤ U :=
            hImage ▸ (imageOver_le_iff e he hWS.le hV).mpr hWV
          have hEq := hU.2 _ hWT hWU
          apply le_antisymm hWV
          exact (imageOver_le_iff e he hV hWS.le).mp (hImage.trans hEq.symm).le
      rw [step_image_eq e he hStep hS hT recoverSmall] at hImage
      exact hImage ▸ hStep
    obtain ⟨f, hf, hfMax⟩ := largestGap hS hStop
    obtain ⟨g, hg, hgMax⟩ := largestGap hT htStop
    let U := fillLargest hf hfMax
    let V := fillLargest hg hgMax
    have hU : SingleStep S U := fillLargest_step hf hfMax
    have hV : SingleStep T V := fillLargest_step hg hgMax
    by_cases hUnique : ∀ W, SingleStep S W → W = U
    · have hVU : V = U := hUnique V (commonBack V hV)
      have hUniqueT : ∀ W, SingleStep T W → W = V := fun W hW =>
        (hUnique W (commonBack W hW)).trans hVU.symm
      have hImage := step_image_eq e he hU hS hT recoverSmall
      have hOT : T ≤ V := hV.1.le
      have hIdeal : e (ofOver hU.1.le) = ofOver hOT := by
        apply Subtype.ext
        exact congrArg (fun W : AddSubmonoid ℕ => (W : Set ℕ)) (hImage.trans hVU.symm)
      have hParity : (∃ n, n + n = f) ↔ ∃ n, n + n = g := by
        rw [midpoint_iff hf hfMax hUnique, midpoint_iff hg hgMax hUniqueT]
        constructor
        · rintro ⟨I, hI, hN⟩
          refine ⟨e I, fun h => hI (e.injective (h.trans (baseEquiv e he).symm)), ?_⟩
          intro h
          apply hN
          apply e.injective
          rwa [he, hIdeal]
        · rintro ⟨J, hJ, hN⟩
          refine ⟨e.symm J, ?_, ?_⟩
          · intro h
            have h' := congrArg e h
            rw [e.apply_symm_apply, baseEquiv e he] at h'
            exact hJ h'
          · intro h
            have h' := congrArg e h
            rw [he, e.apply_symm_apply, hIdeal] at h'
            exact hN h'
      have hSameParity : (f % 2 = 0) ↔ (g % 2 = 0) := by
        constructor
        · intro h
          obtain ⟨n, hn⟩ := hParity.mp ⟨f / 2, by omega⟩
          omega
        · intro h
          obtain ⟨n, hn⟩ := hParity.mpr ⟨g / 2, by omega⟩
          omega
      have hUS : ((U : Set ℕ)ᶜ).Finite := hS.subset (Set.compl_subset_compl.mpr hU.1.le)
      have hCardS := gapCard_step hU hS hUS
      have hCardT := gapCard_step (common U hU) hT hUS
      have hCountS := gap_count hS hf hfMax hUnique
      have hCountT := gap_count hT hg hgMax hUniqueT
      have hfg : f = g := by
        by_cases hEven : f % 2 = 0
        · simp only [ite_eq_left hEven, ite_eq_left (hSameParity.mp hEven)] at hCountS hCountT
          have := hSameParity.mp hEven
          omega
        · have hOdd : g % 2 ≠ 0 := fun hgEven => hEven (hSameParity.mpr hgEven)
          simp only [ite_eq_right hEven, ite_eq_right hOdd] at hCountS hCountT
          omega
      apply SetLike.coe_injective
      rw [fill_remove hf hfMax, fill_remove hg hgMax]
      change (U : Set ℕ) \ {f} = (V : Set ℕ) \ {g}
      rw [hVU, hfg]
    · push Not at hUnique
      obtain ⟨W, hW, hWU⟩ := hUnique
      exact (intersect_steps hW hU hWU hS).symm.trans
        (intersect_steps (common W hW) (common U hU) hWU hT)

end IdealMonoidRecovery

theorem wishpool_solution : wishpool_target_prop := by
  intro S T hS hT hEquiv
  exact IdealMonoidRecovery.recover hS hT hEquiv

