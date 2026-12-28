private lemma split_x {ch : C1Chart} {c1 c2 r1 r2 : Real}
    (hL : BoxCovered1 ch (c1 - r1 / 2) c2 (r1 / 2) r2)
    (hR : BoxCovered1 ch (c1 + r1 / 2) c2 (r1 / 2) r2) :
    BoxCovered1 ch c1 c2 r1 r2 := by
  intro p x y hp hin
  have hx := abs_le.mp hin.1
  rcases le_total x c1 with hle | hge
  . exact hL p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)
  . exact hR p x y hp (And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) hin.2)

private lemma split_y {ch : C1Chart} {c1 c2 r1 r2 : Real}
    (hL : BoxCovered1 ch c1 (c2 - r2 / 2) r1 (r2 / 2))
    (hR : BoxCovered1 ch c1 (c2 + r2 / 2) r1 (r2 / 2)) :
    BoxCovered1 ch c1 c2 r1 r2 := by
  intro p x y hp hin
  have hy := abs_le.mp hin.2
  rcases le_total (ch.snd y) c2 with hle | hge
  . exact hL p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))
  . exact hR p x y hp (And.intro hin.1 (abs_le.mpr (And.intro (by linarith) (by linarith))))

private lemma box_of_eq {ch : C1Chart} {c1 c2 r1 r2 c1' c2' r1' r2' : Real}
    (h : BoxCovered1 ch c1 c2 r1 r2)
    (h1 : c1 = c1') (h2 : c2 = c2') (h3 : r1 = r1') (h4 : r2 = r2') :
    BoxCovered1 ch c1' c2' r1' r2' := by
  subst h1; subst h2; subst h3; subst h4; exact h

