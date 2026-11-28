# Verified facts for later visualization (not a script or slide deck)

- n hidden states; rank r calibrated sensor; distinguish model pair versus reverse a word.
- For n=4, r=2: worst PSD model comparison length 5; reversal length 6. Z01's exact four-state example has 0 differences through length 4, 32/32 pair differences at length 5, and 32/64 reversal differences at length 6.
- General rank-class maximum comparison length 2(n−r)+1. Rank n: two observations recover the sampled transition. Distinct rows and common calibration/stationarity matter.
- A three-state biased cycle can complete a full phase rotation between sampling instants, making sampled transition identical to the reversible one at all word lengths; the underlying rates remain different.
- A larger window 2(n−r)+3 with positive singular-value floor gives stable inversion; bounded exit rate gives the floor. Mixing is an extra assumption for the KL/test estimates.
- Priority unresolved; original scoped reviews and exact numerical certificates exist. No continuous monitoring or physical dissipation claim.
