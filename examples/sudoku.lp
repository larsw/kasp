% Sudoku on a board of b*b by b*b cells (b = 3 gives the usual 9 by 9 board).
% Input: given(Row,Column,Value) for the clues; without clues, all filled boards.
#const b = 3.
index(1..b*b).
box(R,C,((R-1)/b)*b + (C-1)/b) :- index(R), index(C).
1 { value(R,C,V) : index(V) } 1 :- index(R), index(C).
:- value(R,C1,V), value(R,C2,V), C1 < C2.
:- value(R1,C,V), value(R2,C,V), R1 < R2.
:- value(R1,C1,V), value(R2,C2,V), box(R1,C1,B), box(R2,C2,B), R1 < R2.
:- value(R,C1,V), value(R,C2,V), box(R,C1,B), box(R,C2,B), C1 < C2.
:- given(R,C,V), not value(R,C,V).
#show value/3.
