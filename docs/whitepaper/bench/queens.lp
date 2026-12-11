% n queens: one queen per row, no two on a column or a diagonal.
#const n = 8.
row(1..n).
{ q(R,C) : row(C) } = 1 :- row(R).
:- q(R1,C), q(R2,C), R1 < R2.
:- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C2 - C1.
:- q(R1,C1), q(R2,C2), R1 < R2, R2 - R1 = C1 - C2.
#show q/2.
