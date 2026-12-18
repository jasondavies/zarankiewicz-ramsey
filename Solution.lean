module

public import ZarRamsey

@[expose] public section

/-!
# Solutions

The library proves each declaration named in comparator.json under the same name
as its statement in Challenge.lean. This module imports only the proof library.

Constructions and FourDeletion prove the four-deletion results. Uniform and Converse
handle larger deletions. Saving and Sharpness give the Ramsey estimates and their
limitation. The separate order-six bound is proved in OrderSix.
-/
