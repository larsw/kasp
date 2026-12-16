% Numerical 3-dimensional matching: pair every x with one y and one z so that each triple adds
% up to the target and every y and z is used once.
% Input: x(Id,Value), y(Id,Value), z(Id,Value) and target(T).
candidate(I,J,K) :- x(I,A), y(J,B), z(K,C), target(T), A + B + C = T.
{ pick(I,J,K) } :- candidate(I,J,K).
:- x(I,_), not 1 = #count { J,K : pick(I,J,K) }.
:- y(J,_), not 1 = #count { I,K : pick(I,J,K) }.
:- z(K,_), not 1 = #count { I,J : pick(I,J,K) }.
#show pick/3.
