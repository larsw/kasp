% N queens: place n queens on an n by n board so that none attacks another.
% The constant n is the size of the board; there is no other input.
#const n = 8.
index(1..n).
1 { queen(R,C) : index(C) } 1 :- index(R).
:- queen(R1,C), queen(R2,C), R1 < R2.
:- queen(R1,C1), queen(R2,C2), R1 < R2, C2 - C1 = R2 - R1.
:- queen(R1,C1), queen(R2,C2), R1 < R2, C1 - C2 = R2 - R1.
#show queen/2.
